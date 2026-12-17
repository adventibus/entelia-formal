/-
  Entelia-Core — Proofs: registration consistency (`spec/core.md`: the registry contract, registry ownership
  consistency)

  The Concrete Execution Model proof of registration consistency (`registry_entries_owned`) is for a
  registry of `M0` whose every commit keeps its entries. Registry ownership consistency is for a registry
  created in `M0` or at run time, whose retained commits are consistent, from the hypothesis on its data
  before any retained commit. The invariant is the Concrete Execution Model's (`RegistrationInvariant`:
  consistency at every journal prefix and on a held right's view). Two facts are added: every commit of the
  registry is in its retained history right after it, so it is consistent; and when the registry is created
  by another executor's commit, its retained history is empty, because a retained commit sits at a journal
  position no smaller than the creating record of the identity it was made under.
-/

import Entelia.Core.Contract.Proofs.EnvironmentDelivery

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

/-! ## Retained histories along a run -/

section History

variable {W X U E C : Type} [DecidableEq U]

theorem historyFrom_append (cre : ExecutorIdentity U) :
    ∀ (k : Nat) (h : List (CommittedExecution E C)) (l : List (TraceStep W X U E C))
      (st : TraceStep W X U E C),
      historyFrom cre k h (l ++ [st]) = historyStep cre (k + l.length) (historyFrom cre k h l) st
  | _, _, [], _ => rfl
  | k, h, s :: l, st => by
    simp only [List.cons_append, historyFrom, List.length_cons]
    rw [historyFrom_append cre (k + 1) _ l st]
    congr 1
    omega

theorem retainedHistory_succ (cre : ExecutorIdentity U) {tr : List (TraceStep W X U E C)} {j : Nat}
    {st : TraceStep W X U E C} (hj : tr[j]? = some st) :
    retainedHistory cre (tr.take (j + 1)) = historyStep cre j (retainedHistory cre (tr.take j)) st := by
  have hlt : j < tr.length := by
    rcases Nat.lt_or_ge j tr.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have ht : tr.take (j + 1) = tr.take j ++ [st] := by
    rw [List.take_succ, hj]
    rfl
  unfold retainedHistory
  rw [ht, historyFrom_append]
  simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]

end History


/-! ## The registry invariant along a run -/

section Registration

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

/-- Retained commits of `creR` lie below the journal, at or after the record that created the
    identity they were made under. -/
def HistoryBelow (creR : ExecutorIdentity U) (J : List (Record U E C)) (h : List (CommittedExecution E C)) :
    Prop :=
  ∀ c ∈ h, c.journalPosition < J.length ∧ ∀ g i n, creR = .allocated g i n → i ≤ c.journalPosition

theorem alloc_le_length {M0 : RawState4 U E C} {J : List (Record U E C)} {a : U} {g i n : Nat}
    (h : (identities M0 J).executor a = some (.allocated g i n)) : i ≤ J.length := by
  obtain ⟨_, hj, _⟩ := identities_executor_allocated h
  have : i - 1 < J.length := by
    rcases Nat.lt_or_ge (i - 1) J.length with h1 | h1
    · exact h1
    · simp [List.getElem?_eq_none h1] at hj
  omega

theorem historyBelow_append {M0 : RawState4 U E C} {creR : ExecutorIdentity U} {J : List (Record U E C)}
    {h : List (CommittedExecution E C)} {a : U} {rec : Record U E C} {j : Nat} {Λ : LocalView E C}
    {lw : List (LocalStep E C)} (hI : HistoryBelow creR J h) (hid : (identities M0 J).executor a = some creR) :
    HistoryBelow creR (J ++ [rec]) (h ++ [⟨j, J.length, Λ, lw⟩]) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨h1, h2⟩ := hI c hc
    exact ⟨by simp; omega, h2⟩
  · rw [List.mem_singleton] at hc
    subst hc
    refine ⟨by simp, fun g i n he => ?_⟩
    subst he
    exact alloc_le_length hid

theorem historyBelow_keep {creR : ExecutorIdentity U} {J : List (Record U E C)}
    {h : List (CommittedExecution E C)} {rec : Record U E C} (hI : HistoryBelow creR J h) :
    HistoryBelow creR (J ++ [rec]) h := by
  intro c hc
  obtain ⟨h1, h2⟩ := hI c hc
  exact ⟨by simp; omega, h2⟩

/-- `HistoryBelow` across one Concrete Execution Model transition. -/
theorem historyBelow_step {M0 : RawState4 U E C} {creR : ExecutorIdentity U}
    {h : List (CommittedExecution E C)} {s s' : DEMState W X U E C} {l : Label W X U E C} (j : Nat)
    (hst : CEMStep ℓ M0 s l s') (hI : HistoryBelow creR s.k.J h) :
    HistoryBelow creR s'.k.J (historyStep creR j h ⟨s, l, s'⟩) := by
  cases hst with
  | other hd hne =>
    cases hd with
    | forget => assumption
    | acquire => exact hI
    | release => exact hI
    | revoke => exact hI
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid _ hce =>
      obtain ⟨_, _, _, _, hJ, _⟩ := hce
      show HistoryBelow creR k'.J (historyStep creR j h ⟨s, .commit cre w x n [], _⟩)
      rw [hJ]
      simp only [historyStep]
      by_cases hc : cre = creR
      · subst hc
        rw [if_pos rfl, hR]
        exact historyBelow_append hI hid
      · rw [if_neg hc]
        exact historyBelow_keep hI
    | @restore i k' hres =>
      obtain ⟨hi, rfl⟩ := hres
      intro c hc
      simp only [historyStep, List.mem_filter, decide_eq_true_eq] at hc
      obtain ⟨h1, h2⟩ := hI c hc.1
      exact ⟨by simp [List.length_take]; omega, h2⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid _ _ hcom _ _ =>
    obtain ⟨_, _, _, hJ, _⟩ := hcom
    show HistoryBelow creR k'.J (historyStep creR j h ⟨s, .commit cre w x n lw, _⟩)
    rw [hJ]
    simp only [historyStep]
    by_cases hc : cre = creR
    · subst hc
      rw [if_pos rfl, hR]
      exact historyBelow_append hI hid
    · rw [if_neg hc]
      exact historyBelow_keep hI

/-- `registrationInvariant_step` for a registry created in `M0` or at run time: a registry created by
    another executor's commit satisfies the invariant by `hnew`. -/
theorem rInv_step_created {M0 : RawState4 U E C} (hv : Valid4 M0) {Reg : C → Endpoint E → Prop}
    {creR : ExecutorIdentity U} {s s' : DEMState W X U E C} {l : Label W X U E C} (hs : DEMReachable ℓ M0 s)
    (hst : CEMStep ℓ M0 s l s')
    (hconf : ∀ w x n lw, l = .commit creR w x n lw → ∀ r, s.right creR = some r →
      KeepsEntriesOwned ℓ Reg r.view lw ∧ CanonicalNames r.id r.count 1 lw)
    (hnew : ∀ b g m, (identities M0 s'.k.J).executor b = some creR → b ∉ s.k.M.2.dom →
      creR = .allocated g (s.k.J.length + 1) m → s'.k.J.length = s.k.J.length + 1 → ∀ d q,
      s'.k.M.2.lookup b = some d → Reg d q → ownerOf s'.k.M q = some b)
    (hI : RegistrationInvariant M0 Reg creR s) : RegistrationInvariant M0 Reg creR s' := by
  obtain ⟨hP, hW⟩ := hI
  have hs' : DEMReachable ℓ M0 s' := distributedReachable_step hs ⟨l, hst.toDEMStep⟩
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s hs)
  have hV' : ValidE ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) s' hs')
  have hreg := registrationConsistentAt_current hV (atEveryPrefix_full hP)
  cases hst with
  | other h hne =>
    cases h with
    | forget => exact ⟨hP, hW⟩
    | @acquire cre w x a hnone ha hex _ =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : creR = cre
      · subst hc
        rw [setAt_self] at hr
        cases hr
        obtain ⟨cre', hd, hcre', _⟩ := hex
        obtain ⟨d, hdd⟩ := FinMap.mem_dom_iff_exists.1 hd
        have hq' : Reg d q := by
          have : (observe s.k a).data = d := by simp [observe, hdd]
          rw [← this]; exact hq
        exact hreg a d q ha hdd hq'
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @release cre =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : creR = cre
      · subst hc; simp [setAt_self] at hr
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @revoke cre =>
      refine ⟨hP, fun r hr q hq => ?_⟩
      dsimp only at hr
      by_cases hc : creR = cre
      · subst hc; simp [setAt_self] at hr
      · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR hid hrep hce =>
      have hids := identities_emptyCommit hce
      obtain ⟨cre', _, _, hM, hJ, _⟩ := hce
      refine ⟨?_, fun r hr q hq => ?_⟩
      · show AtEveryPrefix (RegistrationConsistentAt M0 Reg creR) k'.J
        rw [hJ] at hids ⊢
        refine atEveryPrefix_append hP ?_
        have hr' : replay M0 (s.k.J ++ [⟨s.k.η, cre', [], some V⟩]) = replay M0 s.k.J := by
          have h1 := hV'.2.2.1; have h2 := hV.2.2.1
          change replay M0 k'.J = k'.M at h1
          rw [hJ] at h1; rw [h1, hM, h2]
        intro b d q hb hd hq
        rw [hids] at hb; rw [hr'] at hd ⊢
        exact atEveryPrefix_full hP b d q hb hd hq
      · dsimp only at hr
        by_cases hc : creR = cre
        · subst hc
          rw [setAt_self] at hr
          cases hr
          exact hW _ hR q hq
        · rw [setAt_ne _ _ hc] at hr; exact hW r hr q hq
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      exact ⟨atEveryPrefix_take hP _, fun r hr => by simp at hr⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext hPN =>
    have hcom0 := hcom
    obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    by_cases hc : creR = cre
    · -- the registry's own commit
      subst hc
      obtain ⟨hkeep, hcan⟩ := hconf w x n lw rfl _ hR
      have hρ : ρ = id := rpath_id_of_canonical hreal.1 hcan hPN
      subst hρ
      cases r with
      | none =>
        have hterm := localExecutionPath_none_terminate hlx.1.2
        have hgone : a ∉ (applyPath s.k.M t).2.dom := path_rede_gone hw (realizationWalk_terminate hreal.1 hterm)
        have hr0 : r' = none := hnext
        subst hr0
        refine ⟨?_, fun r hr => by simp [setAt_self] at hr⟩
        show AtEveryPrefix (RegistrationConsistentAt M0 Reg creR) k'.J
        rw [hJ] at hids hrep' ⊢
        refine atEveryPrefix_append hP ?_
        intro b d q hb hd hq
        rw [hrep', hM] at hd
        rw [hids] at hb
        have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
        by_cases hbd : b ∈ s.k.M.2.dom
        · rw [path_identities_executor hw hbd hb'] at hb
          have hba : b = a := hV.2.2.2.2.2.1 b a _ hb hid
          subst hba
          exact absurd hb' hgone
        · rcases idPath_exec_cases hb with h1 | ⟨m, h1⟩
          · exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h1]; rfl)) hbd
          · rw [h1] at hid
            have := alloc_le_length hid
            omega
      | some Λ' =>
        obtain ⟨Λ'', hupd, hr'⟩ := hnext
        subst hr'
        obtain ⟨hpriv, hown⟩ := updR_id_eq hupd
        obtain ⟨hobs, hrel⟩ := (relatedInvariant_of_reachable hv hs).2 _ _ hR
        have hrel' := own_commit_keeps_related (ℓ := ℓ) (M0 := M0) Λ Λ' Λ'' obs s.k k' creR a lw t id hV hobs
          hrel hid hlx.1 hreal hcom0 hupd
        have hkeep' := hkeep Λ' hlx.1 (hW _ hR)
        refine ⟨?_, fun r hr q hq => ?_⟩
        · show AtEveryPrefix (RegistrationConsistentAt M0 Reg creR) k'.J
          have hk' : RegistrationConsistentAt M0 Reg creR k'.J := by
            intro b d q hb hd hq
            obtain ⟨a1, ha1, hpriv1, hown1⟩ := hrel'
            have hba : b = a1 := hV'.2.2.2.2.2.1 b a1 _ hb ha1
            subst hba
            rw [hrep'] at hd ⊢
            rw [hpriv1] at hd
            cases hd
            rw [hpriv] at hq
            exact (hown1 q ((hown q).2 (hkeep' q hq))).1
          rw [hJ] at hk' ⊢
          exact atEveryPrefix_append hP hk'
        · dsimp only at hr
          rw [setAt_self] at hr
          cases hr
          rw [hpriv] at hq
          exact (hown q).2 (hkeep' q hq)
    · -- another executor's commit
      refine ⟨?_, fun r0' hr q hq => ?_⟩
      · show AtEveryPrefix (RegistrationConsistentAt M0 Reg creR) k'.J
        rw [hJ] at hids hrep' ⊢
        refine atEveryPrefix_append hP ?_
        intro b d q hb hd hq
        have hb0 := hb
        rw [hrep', hM] at hd ⊢
        rw [hids] at hb
        have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
        by_cases hbd : b ∈ s.k.M.2.dom
        · rw [path_identities_executor hw hbd hb'] at hb
          have hba : b ≠ a := fun h => hc (by subst h; rw [hb] at hid; exact Option.some.inj hid)
          rw [path_lookup_other hw hba hbd] at hd
          exact path_owner_keep hw hba (hreg b d q hb hd hq)
        · rcases idPath_exec_cases hb with h1 | ⟨m, h1⟩
          · exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h1]; rfl)) hbd
          · have := hnew b _ m (by show (identities M0 k'.J).executor b = _; rw [hJ]; exact hb0) hbd h1
              (by show k'.J.length = _; rw [hJ]; simp) d q
              (by show k'.M.2.lookup b = _; rw [hM]; exact hd) hq
            rwa [show k'.M = applyPath s.k.M t from hM] at this
      · dsimp only at hr
        rw [setAt_ne _ _ hc] at hr
        exact hW r0' hr q hq


end Registration


/-! ## Registry ownership consistency -/

section Main

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

theorem stateAt_zero (M0 : RawState4 U E C) (tr : List (TraceStep W X U E C)) :
    stateAt M0 tr 0 = distributedInit M0 := by
  cases tr <;> rfl

/-- The registry contract, registry ownership consistency (`RegistrationConsistency`). -/
theorem registration_consistency {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (R : Registry.Role N K E Msg) : RegistrationConsistency (W := W) ℓ M0 R := by
  intro tr creR hrun hcan hconf h0
  have key : ∀ j ≤ tr.length, RegistrationInvariant M0 (Registry.Designates R) creR (stateAt M0 tr j) ∧
      HistoryBelow creR (stateAt M0 tr j).k.J (retainedHistory creR (tr.take j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hz := stateAt_zero (W := W) M0 tr
      have he : retainedHistory creR (tr.take 0) = ([] : List (CommittedExecution E C)) := by
        simp [retainedHistory, historyFrom]
      refine ⟨?_, by rw [he]; intro c hc; cases hc⟩
      rw [hz]
      refine registrationInvariant_init (fun b d q hb hd hq => ?_)
      have := h0 0 (Nat.zero_le _) he b d (by rw [hz]; exact hb) (by rw [hz]; exact hd) q hq
      rw [hz] at this
      exact this
    | succ j ih =>
      intro hj1
      obtain ⟨hI, hB⟩ := ih (by omega)
      have hlt : j < tr.length := by omega
      obtain ⟨st, hst⟩ : ∃ st, tr[j]? = some st := ⟨tr[j], List.getElem?_eq_getElem hlt⟩
      obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hst
      have hsucc := retainedHistory_succ creR hst
      have hB' : HistoryBelow creR (stateAt M0 tr (j + 1)).k.J
          (retainedHistory creR (tr.take (j + 1))) := by
        rw [hsucc, ← hpost]
        have := historyBelow_step j hstep (by rw [hpre]; exact hB)
        exact this
      refine ⟨?_, hB'⟩
      rw [← hpost]
      refine rInv_step_created hrun.2.1 (by rw [hpre]; exact coreRun_reachable_distributed hrun.1 j) hstep
        ?_ ?_ (by rw [hpre]; exact hI)
      · intro w x n lw hl r hr
        refine ⟨fun Λ' hlx hown => ?_, hcan st (List.mem_of_getElem? hst) w x n lw hl r hr⟩
        have hmem : (⟨j, st.pre.k.J.length, r.view, lw⟩ : CommittedExecution E C) ∈
            retainedHistory creR (tr.take (j + 1)) := by
          rw [hsucc]
          unfold historyStep
          rw [hl]
          simp [hr]
        exact ((hconf (j + 1) hj1 _ hmem) Λ' hlx).1 hown
      · intro b g m hb hbd hcre hlen d q hd hq
        have hempty : retainedHistory creR (tr.take (j + 1)) = ([] : List (CommittedExecution E C)) := by
          cases hh : retainedHistory creR (tr.take (j + 1)) with
          | nil => rfl
          | cons c _ =>
            obtain ⟨h1, h2⟩ := hB' c (by rw [hh]; exact List.mem_cons_self)
            have h3 := h2 g _ m hcre
            rw [← hpost, hlen] at h1
            omega
        have := h0 (j + 1) hj1 hempty b d (by rw [← hpost]; exact hb) (by rw [← hpost]; exact hd) q hq
        rw [← hpost] at this
        exact this
  intro j hj b d hb hd p hp
  obtain ⟨hI, -⟩ := key j hj
  have hV : ValidE ℓ M0 (stateAt M0 tr j).k :=
    reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 j))
  exact registrationConsistentAt_current hV (atEveryPrefix_full hI.1) b d p hb hd hp

end Main

end Entelia.Core
