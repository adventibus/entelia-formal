/-
  Entelia-Core — Proofs: a retained history is a chain of the executor's own states
  (`spec/core.md`: formalization of the contracts, step 3)

  In a Core run, the retained history of every executor, restores included, is linked:
  its first commit starts from the executor's creation data, and each later commit starts
  from the data the previous one ended with (`retained_linked`). This is what lets a
  program's own state, carried from commit to commit, be read along its retained history: a
  witness program's contract is then a property of the chain of its commits.

  The proof is an invariant over every prefix of the journal (as for stability and preservation of types and
  the program guarantees): for each prefix, the data an executor has in its replay is where its retained
  commits below that prefix end. A commit appends an entry that starts from the data the right observed
  (Distributed Execution Model `ViewRelated`, validity of held views) and ends with the data after it (view
  advancement by own commits); a restore keeps the commits below its prefix, which are a prefix of the
  history.
-/

import Entelia.Core.Contract.Proofs.CompositionUnit

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

section Linked

variable {E C : Type} [DecidableEq E] [CommMonoid C]

/-- A history linked from data `d`: each commit starts from the data the previous one ended
    with, the first from `d`. -/
def Linked : Option C → List (CommittedExecution E C) → Prop
  | _, [] => True
  | d, c :: h => d = some c.view.data ∧ Linked ((commitFinalView c).map (·.data)) h

/-- The data a history from data `d` ends with. -/
def endData : Option C → List (CommittedExecution E C) → Option C
  | d, [] => d
  | _, c :: h => endData ((commitFinalView c).map (·.data)) h

theorem linked_append :
    ∀ (d : Option C) (h : List (CommittedExecution E C)) (c : CommittedExecution E C),
      Linked d (h ++ [c]) ↔ Linked d h ∧ endData d h = some c.view.data
  | d, [], c => by simp [Linked, endData]
  | d, c0 :: h, c => by
    simp only [List.cons_append, Linked, endData]
    rw [linked_append _ h c]
    exact ⟨fun ⟨a, b, e⟩ => ⟨⟨a, b⟩, e⟩, fun ⟨⟨a, b⟩, e⟩ => ⟨a, b, e⟩⟩

theorem endData_append :
    ∀ (d : Option C) (h : List (CommittedExecution E C)) (c : CommittedExecution E C),
      endData d (h ++ [c]) = (commitFinalView c).map (·.data)
  | _, [], _ => rfl
  | _, _ :: h, c => endData_append _ h c

theorem linked_left :
    ∀ {d : Option C} {h1 h2 : List (CommittedExecution E C)}, Linked d (h1 ++ h2) → Linked d h1
  | _, [], _, _ => trivial
  | _, _ :: _, _, ⟨a, b⟩ => ⟨a, linked_left b⟩

/-- The data a non-empty history ends with does not depend on where it starts. -/
theorem endData_cons (d d' : Option C) (c : CommittedExecution E C) (h : List (CommittedExecution E C)) :
    endData d (c :: h) = endData d' (c :: h) := rfl

/-- A filter that keeps nothing (without `Classical`, unlike `List.filter_eq_nil_iff`). -/
theorem filter_nil_of {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ b ∈ l, ¬ p b = true) → l.filter p = []
  | [], _ => rfl
  | b :: l, h => by
    rw [List.filter_cons_of_neg (h b List.mem_cons_self)]
    exact filter_nil_of (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- Commits ordered by journal position: those below `i` are a prefix. -/
theorem filter_journalPosition_prefix (i : Nat) :
    ∀ {h : List (CommittedExecution E C)},
      h.Pairwise (fun a b => a.journalPosition < b.journalPosition) →
      ∃ h2, h = h.filter (fun c => decide (c.journalPosition < i)) ++ h2
  | [], _ => ⟨[], rfl⟩
  | c :: h, hp => by
    obtain ⟨hc, hp⟩ := List.pairwise_cons.1 hp
    by_cases hlt : c.journalPosition < i
    · obtain ⟨h2, he⟩ := filter_journalPosition_prefix i hp
      refine ⟨h2, ?_⟩
      rw [List.filter_cons_of_pos (p := fun (c : CommittedExecution E C) => decide (c.journalPosition < i)) (decide_eq_true hlt), List.cons_append, ← he]
    · refine ⟨c :: h, ?_⟩
      rw [List.filter_cons_of_neg (p := fun (c : CommittedExecution E C) => decide (c.journalPosition < i)) (fun h' => hlt (of_decide_eq_true h'))]
      rw [filter_nil_of (fun b hb h' =>
        hlt (Nat.lt_trans (hc b hb) (of_decide_eq_true h')))]
      rfl

/-- A linked history, by position: the first commit starts from `d`, and commit `k + 1`
    starts from the data commit `k` ended with. -/
theorem linked_getElem :
    ∀ {d : Option C} {h : List (CommittedExecution E C)}, Linked d h →
      (∀ c, h[0]? = some c → d = some c.view.data) ∧
      ∀ (k : Nat) c c', h[k]? = some c → h[k + 1]? = some c' →
        (commitFinalView c).map (·.data) = some c'.view.data
  | _, [], _ => ⟨fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  | _, c0 :: h, ⟨h1, h2⟩ => by
    obtain ⟨g1, g2⟩ := linked_getElem h2
    refine ⟨fun c hc => by simp at hc; subst hc; exact h1, fun k c c' hk hk' => ?_⟩
    cases k with
    | zero =>
      simp at hk; subst hk
      exact g1 c' (by simpa using hk')
    | succ k => exact g2 k c c' (by simpa using hk) (by simpa using hk')

end Linked

section Run

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

/-- Creation data survive the journal's extension. -/
theorem linked_creData_append {M0 : RawState4 U E C} {J : List (Record U E C)} {cre : ExecutorIdentity U}
    {h : List (CommittedExecution E C)} (J2 : List (Record U E C))
    (hl : Linked (creationData M0 J cre) h) : Linked (creationData M0 (J ++ J2) cre) h := by
  cases h with
  | nil => trivial
  | cons c h =>
    obtain ⟨h1, h2⟩ := hl
    exact ⟨creationData_append J2 h1, h2⟩

theorem endData_creData_append {M0 : RawState4 U E C} {J : List (Record U E C)} {cre : ExecutorIdentity U}
    {h : List (CommittedExecution E C)} {x : C} (J2 : List (Record U E C))
    (he : endData (creationData M0 J cre) h = some x) : endData (creationData M0 (J ++ J2) cre) h = some x := by
  cases h with
  | nil => exact creationData_append J2 he
  | cons c h => exact he

/-- Creation data survive a restore that keeps the creating record. -/
theorem creData_take {M0 : RawState4 U E C} {J : List (Record U E C)} {cre : ExecutorIdentity U} {d : C} {m : Nat}
    (h : creationData M0 J cre = some d) (hm : ∀ g i n, cre = .allocated g i n → i < m) :
    creationData M0 (J.take m) cre = some d := by
  cases cre with
  | initial a => exact h
  | allocated g i n =>
    have hi := hm g i n rfl
    simp only [creationData] at h ⊢
    rw [List.getElem?_take_of_lt (by omega)]
    exact h

/-- The history invariant of one executor at a journal `J`: its retained commits lie below
    `J`, in journal order, linked from its creation data; and for every prefix of `J`, its
    data in the replay of that prefix is where its commits below the prefix end. -/
def LinkedInvariantAt (M0 : RawState4 U E C) (J : List (Record U E C)) (cre : ExecutorIdentity U)
    (h : List (CommittedExecution E C)) : Prop :=
  HistoryBelow cre J h ∧ h.Pairwise (fun a b => a.journalPosition < b.journalPosition) ∧
  Linked (creationData M0 J cre) h ∧
  ∀ i ≤ J.length, ∀ b d, (identities M0 (J.take i)).executor b = some cre →
    (replay M0 (J.take i)).2.lookup b = some d →
    endData (creationData M0 (J.take i) cre) (h.filter (fun c => decide (c.journalPosition < i))) = some d

theorem linkedInvariantAt_init (M0 : RawState4 U E C) (cre : ExecutorIdentity U) : LinkedInvariantAt M0 [] cre [] := by
  refine ⟨fun c hc => absurd hc List.not_mem_nil, List.Pairwise.nil, trivial, ?_⟩
  intro i _ b d hb hd
  simp only [List.take_nil, List.filter_nil, endData] at hb hd ⊢
  have hb' : (if b ∈ M0.2.dom then some (ExecutorIdentity.initial b) else none) = some cre := hb
  split at hb'
  · cases hb'
    exact hd
  · cases hb'

theorem pairwise_append_entry {J : List (Record U E C)} {cre : ExecutorIdentity U}
    {h : List (CommittedExecution E C)} {e : CommittedExecution E C} (hB : HistoryBelow cre J h)
    (hp : h.Pairwise (fun a b => a.journalPosition < b.journalPosition))
    (he : e.journalPosition = J.length) :
    (h ++ [e]).Pairwise (fun a b => a.journalPosition < b.journalPosition) := by
  refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  rw [he]
  exact (hB a ha).1

theorem filter_below_length {J : List (Record U E C)} {cre : ExecutorIdentity U} {h : List (CommittedExecution E C)}
    (hB : HistoryBelow cre J h) :
    h.filter (fun c => decide (c.journalPosition < J.length)) = h :=
  List.filter_eq_self.2 (fun c hc => by simpa using (hB c hc).1)

theorem filter_append_not_below {h : List (CommittedExecution E C)} {e : CommittedExecution E C} {i : Nat}
    (he : ¬ e.journalPosition < i) :
    (h ++ [e]).filter (fun c => decide (c.journalPosition < i)) =
      h.filter (fun c => decide (c.journalPosition < i)) := by
  rw [List.filter_append, List.filter_cons_of_neg (by simpa using he), List.filter_nil,
    List.append_nil]

/-- The data a live executor has at a valid state is where its whole retained history ends. -/
theorem endData_eq_current_data {M0 : RawState4 U E C} {J : List (Record U E C)} {cre : ExecutorIdentity U}
    {h : List (CommittedExecution E C)} (hI : LinkedInvariantAt M0 J cre h) {b : U} {d : C}
    (hb : (identities M0 J).executor b = some cre) (hd : (replay M0 J).2.lookup b = some d) :
    endData (creationData M0 J cre) h = some d := by
  have := hI.2.2.2 J.length (Nat.le_refl _) b d (by rw [List.take_length]; exact hb)
    (by rw [List.take_length]; exact hd)
  rw [List.take_length, filter_below_length hI.1] at this
  exact this

/-- The invariant of the prefixes up to `J` is unchanged by a record appended at the end. -/
theorem linkedInvariantAt_prefix_append {M0 : RawState4 U E C} {J : List (Record U E C)} {cre : ExecutorIdentity U}
    {h h' : List (CommittedExecution E C)} {rec : Record U E C} (hI : LinkedInvariantAt M0 J cre h)
    (hh : ∀ i ≤ J.length, h'.filter (fun c => decide (c.journalPosition < i)) =
      h.filter (fun c => decide (c.journalPosition < i)))
    (i : Nat) (hi : i ≤ J.length) :
    ∀ b d, (identities M0 ((J ++ [rec]).take i)).executor b = some cre →
      (replay M0 ((J ++ [rec]).take i)).2.lookup b = some d →
      endData (creationData M0 ((J ++ [rec]).take i) cre)
        (h'.filter (fun c => decide (c.journalPosition < i))) = some d := by
  rw [List.take_append_of_le_length hi, hh i hi]
  exact hI.2.2.2 i hi

/-- The invariant across one Concrete Execution Model transition at trace index `j`. -/
theorem linkedInvariantAt_step (hv : Valid4 M0) {s s' : DEMState W X U E C} {l : Label W X U E C}
    (hs : DEMReachable ℓ M0 s) (hst : CEMStep ℓ M0 s l s') (j : Nat)
    {hist : ExecutorIdentity U → List (CommittedExecution E C)} (hI : ∀ cre, LinkedInvariantAt M0 s.k.J cre (hist cre)) :
    ∀ cre, LinkedInvariantAt M0 s'.k.J cre (historyStep cre j (hist cre) ⟨s, l, s'⟩) := by
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) s hs)
  have hs' : DEMReachable ℓ M0 s' := distributedReachable_step hs ⟨l, hst.toDEMStep⟩
  have hV' : ValidE ℓ M0 s'.k := reachable_valid hv s'.k (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) s' hs')
  intro cre
  have hB' := historyBelow_step j hst (hI cre).1
  cases hst with
  | other hd hne =>
    cases hd with
    | forget => exact hI cre
    | acquire => exact hI cre
    | release => exact hI cre
    | revoke => exact hI cre
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty creC w x n obs Λ a V k' hR hid _ hce =>
      have hids := identities_emptyCommit hce
      obtain ⟨_, _, _, hM, hJ, _⟩ := hce
      have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
      have hrep : replay M0 s.k.J = s.k.M := hV.2.2.1
      -- the committer's data is the right's view
      obtain ⟨_, a0, ha0, hpriv, _⟩ := held_views_related (W := W) (X := X) (ℓ := ℓ) (M0 := M0) hv s hs creC _ hR
      have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a creC ha0 hid
      subst ha0a
      obtain ⟨hBc, hpc, hlc, hCc⟩ := hI cre
      rw [hJ] at hrep' hids
      refine ⟨hB', ?_, ?_, ?_⟩ <;> (try dsimp only) <;> simp only [historyStep] <;> (try rw [hJ])
      · by_cases hc : creC = cre
        · subst hc
          rw [if_pos rfl, hR]
          exact pairwise_append_entry hBc hpc rfl
        · rw [if_neg hc]; exact hpc
      · by_cases hc : creC = cre
        · subst hc
          rw [if_pos rfl, hR]
          refine (linked_append _ _ _).2 ⟨linked_creData_append _ hlc, ?_⟩
          exact endData_creData_append _ (endData_eq_current_data (hI creC) ha0 (by rw [hrep]; exact hpriv))
        · rw [if_neg hc]; exact linked_creData_append _ hlc
      · intro i hi b d hb hd
        by_cases hle : i ≤ s.k.J.length
        · refine linkedInvariantAt_prefix_append (hI cre) (fun i' hi' => ?_) i hle b d hb hd
          by_cases hc : creC = cre
          · subst hc
            rw [if_pos rfl, hR]
            exact filter_append_not_below (by simp; omega)
          · rw [if_neg hc]
        · have hiJ : i = s.k.J.length + 1 := by simp at hi; omega
          subst hiJ
          rw [List.take_of_length_le (by simp)] at hb hd ⊢
          rw [hids] at hb
          rw [hrep', hM, ← hrep] at hd
          have hend := endData_eq_current_data (hI cre) hb hd
          by_cases hc : creC = cre
          · subst hc
            rw [if_pos rfl, hR]
            have hba : b = a0 := hV.2.2.2.2.2.1 b a0 creC hb ha0
            subst hba
            rw [List.filter_eq_self.2 (fun c hc => by
              rcases List.mem_append.1 hc with hc | hc
              · simpa using Nat.lt_succ_of_lt (hBc c hc).1
              · rw [List.mem_singleton] at hc; subst hc; simp), endData_append]
            rw [hrep] at hd
            rw [hpriv] at hd
            show some Λ.data = some d
            exact hd
          · rw [if_neg hc, List.filter_eq_self.2 (fun c hc => by
              simpa using Nat.lt_succ_of_lt (hBc c hc).1)]
            exact endData_creData_append _ hend
    | @restore i0 k' hres =>
      obtain ⟨hi0, rfl⟩ := hres
      obtain ⟨hBc, hpc, hlc, hCc⟩ := hI cre
      show LinkedInvariantAt M0 (s.k.J.take i0) cre ((hist cre).filter (fun c => decide (c.journalPosition < i0)))
      refine ⟨hB', hpc.filter _, ?_, ?_⟩
      · obtain ⟨h2, he⟩ := filter_journalPosition_prefix i0 hpc
        have hl := hlc
        rw [he] at hl
        have hl' := linked_left hl
        cases hf : (hist cre).filter (fun c => decide (c.journalPosition < i0)) with
        | nil => trivial
        | cons c rest =>
          rw [hf] at hl'
          obtain ⟨h1, h2'⟩ := hl'
          have hcm : c ∈ hist cre := by
            have : c ∈ (hist cre).filter (fun c => decide (c.journalPosition < i0)) := by
              rw [hf]; exact List.mem_cons_self
            exact (List.mem_filter.1 this).1
          have hcl : c.journalPosition < i0 := by
            have : c ∈ (hist cre).filter (fun c => decide (c.journalPosition < i0)) := by
              rw [hf]; exact List.mem_cons_self
            simpa using (List.mem_filter.1 this).2
          refine ⟨creData_take h1 ?_, h2'⟩
          intro g i n he'
          have := (hBc c hcm).2 g i n he'
          omega
      · intro i hi b d hb hd
        have hii : i ≤ i0 := by simp [List.length_take] at hi; omega
        rw [List.take_take, Nat.min_eq_left hii] at hb hd ⊢
        rw [List.filter_filter]
        have hf : ((hist cre).filter fun c =>
            (decide (c.journalPosition < i) && decide (c.journalPosition < i0))) =
            (hist cre).filter (fun c => decide (c.journalPosition < i)) := by
          apply List.filter_congr
          intro c _
          by_cases h1 : c.journalPosition < i
          · simp [h1, Nat.lt_of_lt_of_le h1 hii]
          · simp [h1]
        rw [hf]
        exact hCc i (by omega) b d hb hd
  | @commit creC w x n obs Λ lw a ρ t r k' r' hR hid hlx hreal hcom hnext hP =>
    have hcom0 := hcom
    obtain ⟨cre', ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
    have hids := identities_commit (M0 := M0) hJ
    have hrep' : replay M0 k'.J = k'.M := hV'.2.2.1
    have hrep : replay M0 s.k.J = s.k.M := hV.2.2.1
    obtain ⟨hobs, a0, ha0, hpriv, _⟩ := held_views_related (W := W) (X := X) (ℓ := ℓ) (M0 := M0) hv s hs creC _ hR
    have ha0a : a0 = a := hV.2.2.2.2.2.1 a0 a creC ha0 hid
    subst ha0a
    obtain ⟨hBc, hpc, hlc, hCc⟩ := hI cre
    show LinkedInvariantAt M0 k'.J cre (historyStep cre j (hist cre) ⟨s, .commit creC w x n lw, _⟩)
    rw [hJ] at hrep' hids
    refine ⟨hB', ?_, ?_, ?_⟩ <;> (try dsimp only) <;> simp only [historyStep] <;> (try rw [hJ])
    · by_cases hc : creC = cre
      · subst hc
        rw [if_pos rfl, hR]
        exact pairwise_append_entry hBc hpc rfl
      · rw [if_neg hc]; exact hpc
    · by_cases hc : creC = cre
      · subst hc
        rw [if_pos rfl, hR]
        refine (linked_append _ _ _).2 ⟨linked_creData_append _ hlc, ?_⟩
        exact endData_creData_append _ (endData_eq_current_data (hI creC) ha0 (by rw [hrep]; exact hpriv))
      · rw [if_neg hc]; exact linked_creData_append _ hlc
    · intro i hi b d hb hd
      by_cases hle : i ≤ s.k.J.length
      · refine linkedInvariantAt_prefix_append (hI cre) (fun i' hi' => ?_) i hle b d hb hd
        by_cases hc : creC = cre
        · subst hc
          rw [if_pos rfl, hR]
          exact filter_append_not_below (by simp; omega)
        · rw [if_neg hc]
      · have hiJ : i = s.k.J.length + 1 := by simp at hi; omega
        subst hiJ
        rw [List.take_of_length_le (by simp)] at hb hd ⊢
        rw [hids] at hb
        rw [hrep', hM] at hd
        have hb' : b ∈ (applyPath s.k.M t).2.dom := FinMap.mem_dom_iff_exists.2 ⟨d, hd⟩
        by_cases hbd : b ∈ s.k.M.2.dom
        · rw [path_identities_executor hw hbd hb'] at hb
          by_cases hba : b = a0
          · subst hba
            have hcc : creC = cre := by rw [hid] at hb; exact Option.some.inj hb
            subst hcc
            rw [if_pos rfl, hR]
            rw [List.filter_eq_self.2 (fun c hc => by
              rcases List.mem_append.1 hc with hc | hc
              · simpa using Nat.lt_succ_of_lt (hBc c hc).1
              · rw [List.mem_singleton] at hc; subst hc; simp), endData_append]
            cases r with
            | none =>
              have hterm := localExecutionPath_none_terminate hlx.1.2
              exact absurd hb' (path_rede_gone hw (realizationWalk_terminate hreal.1 hterm))
            | some Λ' =>
              obtain ⟨Λ'', hupd, _⟩ := hnext
              have hrel := own_commit_keeps_related (ℓ := ℓ) (M0 := M0) Λ Λ' Λ'' obs s.k k' creC b lw t ρ hV hobs
                ⟨b, ha0, hpriv, ‹_›⟩ hid hlx.1 hreal hcom0 hupd
              obtain ⟨a1, ha1, hpriv1, _⟩ := hrel
              have hb1 : (identities M0 k'.J).executor b = some creC := by
                rw [hJ, hids, path_identities_executor hw hbd hb']; exact hb
              have ha1b : a1 = b := hV'.2.2.2.2.2.1 a1 b creC ha1 hb1
              subst ha1b
              rw [hM] at hpriv1
              rw [hpriv1] at hd
              cases hd
              show (viewAfterSteps Λ lw).map (·.data) = some Λ''.data
              rw [localExecutionPath_viewAfterSteps hlx.1.2, hupd.1]
              rfl
          · rw [path_lookup_other hw hba hbd] at hd
            have hcne : creC ≠ cre := by
              intro he; subst he
              exact hba (hV.2.2.2.2.2.1 b a0 creC hb ha0)
            rw [if_neg hcne, List.filter_eq_self.2 (fun c hc => by
              simpa using Nat.lt_succ_of_lt (hBc c hc).1)]
            exact endData_creData_append _ (endData_eq_current_data (hI cre) hb (by rw [hrep]; exact hd))
        · have hnone : (identities M0 s.k.J).executor b = none := by
            cases h : (identities M0 s.k.J).executor b with
            | none => rfl
            | some _ => exact absurd ((hV.2.2.2.2.1 b).1 (by rw [h]; rfl)) hbd
          rcases idPath_exec_cases hb with h1 | ⟨m, rfl⟩
          · rw [hnone] at h1; cases h1
          rcases identitiesPath_executor_allocated hb with h1 | ⟨_, _, _, a', v, e, σ, ht⟩
          · rw [hnone] at h1; cases h1
          have hdv : d = v := by rw [path_lookup_spawn hw ht] at hd; exact (Option.some.inj hd).symm
          subst hdv
          -- a new executor: not the committer, and no retained commit yet
          have hcne : creC ≠ .allocated s.k.η (s.k.J.length + 1) m := by
            intro he
            rw [he] at ha0
            exact absurd (alloc_le_length ha0) (by omega)
          have hnil : hist (.allocated s.k.η (s.k.J.length + 1) m) = [] := by
            cases hh : hist (.allocated s.k.η (s.k.J.length + 1) m) with
            | nil => rfl
            | cons c _ =>
              obtain ⟨h1, h2⟩ := hBc c (by rw [hh]; exact List.mem_cons_self)
              have := h2 _ _ _ rfl
              omega
          rw [if_neg hcne, hnil]
          simp only [List.filter_nil, endData]
          simp only [creationData, Nat.add_sub_cancel, List.getElem?_concat_length, ↓reduceIte]
          rw [ht]

/-- Formalization of the contracts step 3: in a Core run, every executor's retained history at every prefix
    of the run is linked from its creation data in the journal of that prefix. -/
theorem retained_linked {M0 : RawState4 U E C} {tr : List (TraceStep W X U E C)}
    (hrun : CoreRun ℓ M0 tr) (hv : Valid4 M0) :
    ∀ t ≤ tr.length, ∀ cre,
      Linked (creationData M0 (stateAt M0 tr t).k.J cre) (retainedHistory cre (tr.take t)) := by
  have key : ∀ t ≤ tr.length, ∀ cre,
      LinkedInvariantAt M0 (stateAt M0 tr t).k.J cre (retainedHistory cre (tr.take t)) := by
    intro t
    induction t with
    | zero =>
      intro _ cre
      have hz : stateAt M0 tr 0 = distributedInit M0 := by cases tr <;> rfl
      rw [hz]
      have he : retainedHistory cre (tr.take 0) = ([] : List (CommittedExecution E C)) := by
        simp [retainedHistory, historyFrom]
      rw [he]
      exact linkedInvariantAt_init M0 cre
    | succ t ih =>
      intro ht
      have hlt : t < tr.length := by omega
      obtain ⟨st, hst⟩ : ∃ st, tr[t]? = some st := ⟨tr[t], List.getElem?_eq_getElem hlt⟩
      obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun hst
      intro cre
      rw [retainedHistory_succ cre hst, ← hpost]
      have hI := ih (by omega)
      rw [← hpre] at hI
      have := linkedInvariantAt_step hv (by rw [hpre]; exact coreRun_reachable_distributed hrun t) hstep t hI cre
      exact this
  intro t ht cre
  exact (key t ht cre).2.2.1

end Run

end Entelia.Core
