/-
  Concrete Execution Model — Proofs: freshness of allocation names (freshness of prescribed names,
  `spec/cem.md` allocation names from rights)

  The invariant: every name allocated in the journal is `(y, m, i)` for an issued right `y`,
  and a right with identity `y` that is still held has a number larger than `m`. It holds
  along the Concrete Execution Model runs, restores included (a restore keeps `Issued` and ends every
  right). So under a held right `(x, n)`, no name `(x, n, i)` is live.

  Over the whole run (`commit_at_most_once`, `newly_live_name_cases`, `allocated_name_never_reallocated`,
  `restore_allocates_nothing`): a commit under right `x` with number `n` happens at most once in the
  physical run, abandoned branches included (at-most-once commit); a step makes a name live that was not
  live only as a new allocation `(x, n, i)` of a non-empty commit under `(x, n)` (the prescribed
  names of allocation names from rights), or as the replay of an allocation of the journal by a restore. So
  no name is allocated twice: once a commit has allocated it, a later step makes it live again only
  by restore, which replays an existing allocation and allocates nothing.
-/

import Entelia.CEM.Machine

namespace Entelia.CEM

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {W X U E0 C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U (ChannelName E0 X) C}

/-- The freshness invariant. -/
def FreshnessInvariant (s : DEMState W X U (ChannelName E0 X) C) : Prop :=
  ∀ j ∈ s.k.J, ∀ t ∈ j.steps, ∀ e, allocatedName t = some e →
    ∃ y m i, e = .allocated y m i ∧ s.issued y ∧
      ∀ cre r, s.right cre = some r → r.id = y → m < r.count

theorem freshnessInvariant_init : FreshnessInvariant (W := W) (distributedInit M0) := by
  intro j hj; simp [distributedInit, init] at hj

theorem freshnessInvariant_step {s s' : DEMState W X U (ChannelName E0 X) C} {l : Label W X U (ChannelName E0 X) C}
    (hRI : RightsInvariant s) (h : CEMStep ℓ M0 s l s') (hI : FreshnessInvariant s) : FreshnessInvariant s' := by
  cases h with
  | other h hne =>
    cases h with
    | forget => assumption
    | @acquire cre w x a _ _ _ hx =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, Or.inl hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc
        simp only [setAt_self, Option.some.injEq] at hc
        subst hc
        dsimp only at hrid
        subst hrid
        exact absurd hy hx
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | @release cre =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc; simp [setAt_self] at hc
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | @revoke cre =>
      intro j hj t ht e he
      obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj t ht e he
      refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc; simp [setAt_self] at hc
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | @commitEmpty cre w x n obs Λ a V k' hR _ _ hce =>
      obtain ⟨cre', _, _, _, hJ, _⟩ := hce
      intro j hj t ht e he
      have hj' : j ∈ s.k.J ∨ j = ⟨s.k.η, cre', [], some V⟩ := by
        change j ∈ k'.J at hj
        rw [hJ] at hj
        simpa only [List.mem_append, List.mem_singleton] using hj
      rcases hj' with hj' | rfl
      · obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj' t ht e he
        refine ⟨y, m, i, rfl, hy, fun c r hc hrid => ?_⟩
        dsimp only at hc
        by_cases hcc : c = cre
        · subst hcc
          simp only [setAt_self, Option.some.injEq] at hc
          subst hc
          exact Nat.lt_succ_of_lt (hr c _ hR hrid)
        · rw [setAt_ne _ _ hcc] at hc; exact hr c r hc hrid
      · exact absurd ht List.not_mem_nil
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      intro j hj t ht e he
      obtain ⟨y, m, i', rfl, hy, _⟩ := hI j (List.mem_of_mem_take hj) t ht e he
      exact ⟨y, m, i', rfl, hy, fun _ _ hc => by simp at hc⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR _ _ _ hc hN hP =>
    obtain ⟨cre', _, _, hJ, _⟩ := hc
    obtain ⟨hiss, huniq⟩ := hRI
    intro j hj t' ht' e he
    have hj' : j ∈ s.k.J ∨ j = ⟨s.k.η, cre', t, none⟩ := by
      change j ∈ k'.J at hj
      rw [hJ] at hj
      simpa only [List.mem_append, List.mem_singleton] using hj
    have hnew : ∀ c r0, setAt s.right cre r' c = some r0 → r0.id = x → c = cre ∧ n < r0.count :=
      fun c r0 hc hrid => by
        by_cases hcc : c = cre
        · subst hcc
          simp only [setAt_self] at hc
          rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
          · rw [h0] at hc; cases hc
          · rw [h1] at hc; cases hc; exact ⟨rfl, Nat.lt_succ_self n⟩
        · rw [setAt_ne _ _ hcc] at hc
          exact absurd (huniq c cre r0 _ hc hR hrid) hcc
    rcases hj' with hj' | rfl
    · obtain ⟨y, m, i, rfl, hy, hr⟩ := hI j hj' t' ht' e he
      refine ⟨y, m, i, rfl, hy, fun c r0 hc hrid => ?_⟩
      dsimp only at hc
      by_cases hcc : c = cre
      · subst hcc
        rw [setAt_self] at hc
        rcases nextRight_cases hN with h0 | ⟨Λ'', h1⟩
        · rw [h0] at hc; cases hc
        · rw [h1] at hc; cases hc
          exact Nat.lt_succ_of_lt (hr c _ hR hrid)
      · rw [setAt_ne _ _ hcc] at hc; exact hr c r0 hc hrid
    · obtain ⟨i, rfl⟩ := prescribedNames_allocated hP t' ht' e he
      refine ⟨x, n, i, rfl, hiss cre _ hR, fun c r0 hc hrid => (hnew c r0 hc hrid).2⟩

/-- The invariant holds along every Concrete Execution Model run. -/
theorem freshnessInvariant_of_reachable {s : DEMState W X U (ChannelName E0 X) C} (h : CEMReachable ℓ M0 s) : FreshnessInvariant s := by
  suffices hs : ∀ s1 s2 : DEMState W X U (ChannelName E0 X) C, (cem ℓ M0).Steps s1 s2 →
      DEMReachable ℓ M0 s1 → FreshnessInvariant s1 → FreshnessInvariant s2 from hs _ _ h (.refl _) freshnessInvariant_init
  intro s1 s2 hs
  induction hs with
  | refl => exact fun _ => id
  | step hst _ ih =>
    obtain ⟨l, hst⟩ := hst
    exact fun h1 hI => ih (distributedReachable_step h1 ⟨l, hst.toDEMStep⟩) (freshnessInvariant_step (rightsInvariant_of_reachable h1) hst hI)

/-- Freshness of prescribed names (freshness): in every state of a Concrete Execution Model run from an
    initial state with initial names, under a held right `(x, n)`, no allocation name `(x, n, i)` is live. -/
theorem prescribed_names_fresh (hv : Valid4 M0) (hN : InitialNames M0) {s : DEMState W X U (ChannelName E0 X) C}
    (h : CEMReachable ℓ M0 s) {cre : ExecutorIdentity U} {r : Right W X (ChannelName E0 X) C}
    (hr : s.right cre = some r) (i : Nat) : ChannelName.allocated r.id r.count i ∉ s.k.M.1.L := by
  intro hm
  have hV : ValidE ℓ M0 s.k := reachable_valid hv s.k (projects_to_em_reachable (W := W) (X := X) s h.toDistributed)
  rw [← hV.2.2.1] at hm
  rcases mem_L_replay M0 s.k.J _ hm with h0 | ⟨j, hj, t, ht, he⟩
  · obtain ⟨e0, he0⟩ := hN _ h0; cases he0
  · obtain ⟨y, m, i', hy, _, hlt⟩ := freshnessInvariant_of_reachable h j hj t ht _ he
    cases hy
    exact Nat.lt_irrefl _ (hlt cre r hr rfl)

/-! ## Allocation names over the whole run -/

/-- At-most-once commit for the Concrete Execution Model runs: a commit under right `x` with number `n`
    happens at most once along the run, restores and abandoned branches included. -/
theorem commit_at_most_once {s0 s1 s2 s3 : DEMState W X U (ChannelName E0 X) C} {cre cre' : ExecutorIdentity U}
    {w w' : W} {x : X} {n : Nat} {lw lw' : List (LocalStep (ChannelName E0 X) C)}
    (h0 : CEMReachable ℓ M0 s0) (h1 : CEMStep ℓ M0 s0 (.commit cre w x n lw) s1)
    (hs : (cem ℓ M0).Steps s1 s2) : ¬ CEMStep ℓ M0 s2 (.commit cre' w' x n lw') s3 :=
  fun h2 => at_most_once s0 s1 s2 s3 cre cre' w w' x n lw lw' h0.toDistributed h1.toDEMStep (cem_steps_toDistributed hs) h2.toDEMStep

/-- The names a Concrete Execution Model step makes live: a new allocation `(x, n, i)` of a non-empty commit
    under `(x, n)`, or, by a restore, a name of the initial state or one allocated by a
    record of the journal (a replay, not a new allocation). Other steps make no name live. -/
theorem newly_live_name_cases {s s' : DEMState W X U (ChannelName E0 X) C} {l : Label W X U (ChannelName E0 X) C}
    (h : CEMStep ℓ M0 s l s') {e : ChannelName E0 X} (he : e ∉ s.k.M.1.L) (he' : e ∈ s'.k.M.1.L) :
    (∃ cre w x n lw i, l = .commit cre w x n lw ∧ lw ≠ [] ∧ e = .allocated x n i) ∨
    (∃ i, l = .restore i ∧ (e ∈ M0.1.L ∨ ∃ j ∈ s.k.J, ∃ t ∈ j.steps, allocatedName t = some e)) := by
  cases h with
  | other h hne =>
    cases h with
    | forget => exact absurd he' he
    | acquire => exact absurd he' he
    | release => exact absurd he' he
    | revoke => exact absurd he' he
    | commit _ _ hlx => exact absurd (hne _ _ _ _ _ rfl) hlx.1.1
    | commitEmpty _ _ _ hce =>
      obtain ⟨_, _, _, hM, _, _⟩ := hce
      exact absurd (hM ▸ he') he
    | @restore i k' hr =>
      obtain ⟨_, rfl⟩ := hr
      right
      refine ⟨i, rfl, ?_⟩
      rcases mem_L_replay M0 (s.k.J.take i) e he' with h1 | ⟨j, hj, t, ht, hte⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, List.mem_of_mem_take hj, t, ht, hte⟩
  | @commit cre w x n obs Λ lw a ρ t r k' r' hR _ hlx _ hc hN hP =>
    obtain ⟨_, ⟨_, _, hM⟩, _, _, _⟩ := hc
    have he2 : e ∈ (applyPath s.k.M t).1.L := hM ▸ he'
    rcases mem_L_applyPath s.k.M t e he2 with h1 | ⟨t', ht', hte⟩
    · exact absurd h1 he
    · obtain ⟨i, rfl⟩ := prescribedNames_allocated hP t' ht' e hte
      exact Or.inl ⟨cre, w, x, n, lw, i, rfl, hlx.1.1, rfl⟩

/-- Freshness of prescribed names over the whole run: a name newly made live by a non-empty commit is never
    newly made live by a later commit, whatever happens in between (restores, abandoned branches,
    other executors' commits). -/
theorem allocated_name_never_reallocated {s0 s1 s2 s3 : DEMState W X U (ChannelName E0 X) C} {cre cre' : ExecutorIdentity U}
    {w w' : W} {x x' : X} {n n' : Nat} {lw lw' : List (LocalStep (ChannelName E0 X) C)}
    (h0 : CEMReachable ℓ M0 s0) (h1 : CEMStep ℓ M0 s0 (.commit cre w x n lw) s1)
    (hs : (cem ℓ M0).Steps s1 s2) (h2 : CEMStep ℓ M0 s2 (.commit cre' w' x' n' lw') s3)
    {e : ChannelName E0 X} (he0 : e ∉ s0.k.M.1.L) (he1 : e ∈ s1.k.M.1.L) (he2 : e ∉ s2.k.M.1.L)
    (he3 : e ∈ s3.k.M.1.L) : False := by
  rcases newly_live_name_cases h1 he0 he1 with ⟨_, _, _, _, _, i, hl, _, rfl⟩ | ⟨_, hl, _⟩
  · cases hl
    rcases newly_live_name_cases h2 he2 he3 with ⟨_, _, _, _, _, i', hl', _, he⟩ | ⟨_, hl', _⟩
    · cases hl'
      cases he
      exact commit_at_most_once h0 h1 hs h2
    · cases hl'
  · cases hl

/-- A restore allocates nothing: every name live after it is a name of the initial state
    or the replay of an allocation `(y, m, i)` recorded in the journal, by an issued right. -/
theorem restore_allocates_nothing (hN : InitialNames M0) {s s' : DEMState W X U (ChannelName E0 X) C} {i : Nat}
    (h0 : CEMReachable ℓ M0 s) (h : CEMStep ℓ M0 s (.restore i) s') {e : ChannelName E0 X}
    (he : e ∈ s'.k.M.1.L) :
    (∃ e0, e = .initial e0) ∨ ∃ j ∈ s.k.J, ∃ t ∈ j.steps, allocatedName t = some e ∧
      ∃ y m i', e = .allocated y m i' ∧ s.issued y := by
  have hk : s'.k = ⟨replay M0 (s.k.J.take i), s.k.J.take i, s.k.η + 1⟩ := by
    cases h with
    | other h _ => cases h with | restore hr => exact hr.2
  rw [hk] at he
  rcases mem_L_replay M0 (s.k.J.take i) e he with h1 | ⟨j, hj, t, ht, hte⟩
  · exact Or.inl (hN e h1)
  · have hj' := List.mem_of_mem_take hj
    obtain ⟨y, m, i', rfl, hy, _⟩ := freshnessInvariant_of_reachable h0 j hj' t ht _ hte
    exact Or.inr ⟨j, hj', t, ht, hte, y, m, i', rfl, hy⟩


/-! ## Allocation occurrences (freshness of prescribed names)

An allocation occurrence is a position of the realized execution of a Concrete Execution Model commit that
allocates a name, whether or not the channel is still live at the end of the commit (it may
be closed by a later step of the same commit). Two occurrences with the same name are the
same position of the same commit: within a commit the position fixes the name `(x, n, j+1)`,
and across a run at-most-once commit forbids a second commit under `(x, n)`. -/

/-- A prescribed-name path allocates `(x, n, i + j)` at its index `j`. -/
theorem prescribedNames_getElem {x : X} {n : Nat} :
    ∀ {i : Nat} {t : List (GlobalStep U (ChannelName E0 X) C)}, PrescribedNames x n i t →
      ∀ {j : Nat} {st : GlobalStep U (ChannelName E0 X) C} {e : ChannelName E0 X},
        t[j]? = some st → allocatedName st = some e → e = .allocated x n (i + j)
  | _, [], _, _, _, _, h, _ => by simp at h
  | i, t0 :: t, ⟨h0, ht⟩, j, st, e, hj, he => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simpa using h0 e he
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have := prescribedNames_getElem ht hj he
      rw [this]; congr 1; omega

/-- Freshness of prescribed names: The Concrete Execution Model step `s —l→ s'` allocates `e` at index `j`
of its realized execution. -/
def AllocationOccurrence (ℓ : C → C → Prop) (M0 : RawState4 U (ChannelName E0 X) C)
    (s : DEMState W X U (ChannelName E0 X) C) (l : Label W X U (ChannelName E0 X) C)
    (s' : DEMState W X U (ChannelName E0 X) C) (e : ChannelName E0 X) (j : Nat) : Prop :=
  ∃ cre w x n lw a obs ρ t, l = .commit cre w x n lw ∧
    Realize ℓ M0 s.k a cre obs lw t ρ ∧ Commit ℓ M0 s.k a t s'.k ∧ PrescribedNames x n 1 t ∧
    ∃ st, t[j]? = some st ∧ allocatedName st = some e

/-- Every allocating position of a Concrete Execution Model commit is an allocation occurrence. -/
theorem allocationOccurrence_of_commit {s s' : DEMState W X U (ChannelName E0 X) C} {cre : ExecutorIdentity U} {w : W}
    {x : X} {n : Nat} {lw : List (LocalStep (ChannelName E0 X) C)}
    (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hne : lw ≠ []) :
    ∃ a obs ρ t, Realize ℓ M0 s.k a cre obs lw t ρ ∧ Commit ℓ M0 s.k a t s'.k ∧
      ∀ j st e, t[j]? = some st → allocatedName st = some e → AllocationOccurrence ℓ M0 s (.commit cre w x n lw) s' e j := by
  cases h with
  | other _ h0 => exact absurd (h0 _ _ _ _ _ rfl) hne
  | @commit _ _ _ _ obs _ _ a ρ t _ _ _ _ _ _ hreal hc _ hP =>
    exact ⟨a, obs, ρ, t, hreal, hc, fun j st e hj he =>
      ⟨cre, w, x, n, lw, a, obs, ρ, t, rfl, hreal, hc, hP, st, hj, he⟩⟩

/-- The name of an allocation occurrence at index `j` of a commit under `(x, n)` is
    `(x, n, j + 1)`. -/
theorem allocationOccurrence_name {s s' : DEMState W X U (ChannelName E0 X) C} {l : Label W X U (ChannelName E0 X) C}
    {e : ChannelName E0 X} {j : Nat} (h : AllocationOccurrence ℓ M0 s l s' e j) :
    ∃ cre w x n lw, l = .commit cre w x n lw ∧ e = .allocated x n (j + 1) := by
  obtain ⟨cre, w, x, n, lw, _, _, _, _, rfl, _, _, hP, st, hj, he⟩ := h
  exact ⟨cre, w, x, n, lw, rfl, by rw [prescribedNames_getElem hP hj he]; congr 1; omega⟩

/-- Freshness of prescribed names within a commit: two allocation occurrences of the same name in one step
    are at the same position. -/
theorem allocationOccurrence_same_position {s s' : DEMState W X U (ChannelName E0 X) C}
    {l : Label W X U (ChannelName E0 X) C} {e : ChannelName E0 X} {j j' : Nat}
    (h : AllocationOccurrence ℓ M0 s l s' e j) (h' : AllocationOccurrence ℓ M0 s l s' e j') : j = j' := by
  obtain ⟨_, _, x, n, _, rfl, rfl⟩ := allocationOccurrence_name h
  obtain ⟨_, _, _, _, _, hl, he⟩ := allocationOccurrence_name h'
  cases hl; cases he; rfl

/-- Freshness of prescribed names over the whole run: two allocation occurrences of the same name are never
    in two different commits of a Concrete Execution Model run, whatever lies between them (restores,
    abandoned branches, other executors' commits), even if neither channel stays live. -/
theorem allocationOccurrence_unique {s0 s1 s2 s3 : DEMState W X U (ChannelName E0 X) C}
    {l1 l2 : Label W X U (ChannelName E0 X) C} {e : ChannelName E0 X} {j j' : Nat}
    (h0 : CEMReachable ℓ M0 s0) (h1 : CEMStep ℓ M0 s0 l1 s1) (hs : (cem ℓ M0).Steps s1 s2)
    (h2 : CEMStep ℓ M0 s2 l2 s3) (ho1 : AllocationOccurrence ℓ M0 s0 l1 s1 e j)
    (ho2 : AllocationOccurrence ℓ M0 s2 l2 s3 e j') : False := by
  obtain ⟨_, _, x, n, _, rfl, rfl⟩ := allocationOccurrence_name ho1
  obtain ⟨_, _, _, _, _, rfl, he⟩ := allocationOccurrence_name ho2
  cases he
  exact commit_at_most_once h0 h1 hs h2

end Entelia.CEM
