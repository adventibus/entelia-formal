/-
  Entelia Atomic Execution Model — Proofs: the summary of a history (`spec/execution.md`: journal summaries,
  extension of a summary to restore from a summary)
-/

import Entelia.Execution.Summary
import Entelia.Execution.Proofs.Worker

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## Records of a legal history act under earlier identities -/

/-- In a legal history numbered from `i`, every record's actor was allocated before the end of
    the history. -/
theorem actor_allocated_before :
    ∀ {M : RawState4 U E C} {ι : Identities U E} {i g : Nat} {J : List (Record U E C)},
      LegalFrom ℓ M ι i g J → AllocatedBefore i 1 ι →
      ∀ j ∈ J, ∀ g' i' n', j.actorIdentity = .allocated g' i' n' → i' < i + J.length
  | _, _, _, _, [], _, _, _, hj, _, _, _, _ => absurd hj List.not_mem_nil
  | _, ι, i, _, j :: J, ⟨_, _, ⟨a, _, _, ha⟩, hrest⟩, hb, j', hj', g', i', n', hact => by
    rcases List.mem_cons.1 hj' with rfl | hj'
    · rw [hact] at ha
      rcases hb.1 a g' i' n' ha with h | ⟨h, _⟩ <;> simp only [List.length_cons] <;> omega
    · have := actor_allocated_before hrest (allocatedBefore_identitiesPath j.steps hb) j' hj' g' i' n' hact
      simp only [List.length_cons]; omega

theorem lastDeclaredContext_foldl_none (cre : ExecutorIdentity U) :
    ∀ (J : List (Record U E C)) (acc : Option (Context E C)), (∀ j ∈ J, j.actorIdentity ≠ cre) →
      J.foldl (fun acc j => if j.actorIdentity = cre then j.declaredContext else acc) acc = acc
  | [], _, _ => rfl
  | j :: J, acc, h => by
    simp only [List.foldl_cons, h j List.mem_cons_self, ite_false]
    exact lastDeclaredContext_foldl_none cre J acc (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

/-- An identity no record acts under has no declaration. -/
theorem lastDeclaredContext_none {cre : ExecutorIdentity U} {J : List (Record U E C)}
    (h : ∀ j ∈ J, j.actorIdentity ≠ cre) : lastDeclaredContext cre J = none :=
  lastDeclaredContext_foldl_none cre J none h

/-- A name whose identity changes along a record's steps gets a new allocation of that record. -/
theorem identitiesPath_executor_new {g i : Nat} {a : U} {cre : ExecutorIdentity U} {ι : Identities U E}
    {w : List (GlobalStep U E C)} (h : (identitiesPath g i 1 ι w).executor a = some cre)
    (hne : ι.executor a ≠ some cre) : ∃ g' n', cre = .allocated g' i n' := by
  cases cre with
  | initial a0 => exact absurd (identitiesPath_executor_initial h) hne
  | allocated g' i' n' =>
    rcases identitiesPath_executor_allocated h with h1 | ⟨_, rfl, _⟩
    · exact absurd h1 hne
    · exact ⟨g', n', rfl⟩

/-! ## Extension of a summary: the summary is a fold -/

/-- Extension of a summary, one record: the summary of a legal history extended by `r` is `summaryStep`. -/
theorem summarize_append_single {J : List (Record U E C)} (hJ : LegalHistory ℓ M0 J) (r : Record U E C) :
    summarize M0 (J ++ [r]) = summaryStep (summarize M0 J) r := by
  simp only [summarize, summaryStep]
  have hι := identities_append_single (M0 := M0) J r
  congr 1
  · simp only [replay]; exact replayFrom_append_single r M0 J
  · funext a
    rw [hι]
    cases hc : (identitiesPath r.generation (J.length + 1) 1 (identities M0 J) r.steps).executor a with
    | none => rfl
    | some cre =>
      simp only [Option.bind, lastDeclaredContext_append]
      by_cases hact : r.actorIdentity = cre
      · simp [hact]
      · simp only [hact, Ne.symm hact, ite_false]
        by_cases hold : (identities M0 J).executor a = some cre
        · simp [hold]
        · simp only [hold, ite_false]
          obtain ⟨g', n', rfl⟩ := identitiesPath_executor_new hc hold
          refine lastDeclaredContext_none fun j hj heq => ?_
          have := actor_allocated_before hJ allocatedBefore_initialIdentities j hj g' _ n' heq
          omega
  · simp

/-- Extension of a summary: the summary of a legal history `J₁ J₂` is the fold of `summaryStep` over `J₂`,
    started from the summary of `J₁`. -/
theorem summarize_append :
    ∀ (J2 J1 : List (Record U E C)), LegalHistory ℓ M0 (J1 ++ J2) →
      summarize M0 (J1 ++ J2) = J2.foldl summaryStep (summarize M0 J1)
  | [], J1, _ => by simp
  | r :: J2, J1, h => by
    have h' : LegalHistory ℓ M0 ((J1 ++ [r]) ++ J2) := by simpa using h
    have hpre : LegalHistory ℓ M0 J1 := by
      have := legalFrom_take J1.length h
      rwa [List.take_left] at this
    rw [show J1 ++ r :: J2 = (J1 ++ [r]) ++ J2 by simp, summarize_append J2 (J1 ++ [r]) h',
      summarize_append_single hpre, List.foldl_cons]

/-! ## The sufficiency of a summary: forward transitions read the summary only -/

section Forward

variable {k : EMState U E C}

/-- The sufficiency of a summary: a commit is exactly a commit read from the summary. -/
theorem commit_iff_summary (hM : replay M0 k.J = k.M) {a : U} {w : List (GlobalStep U E C)}
    {k' : EMState U E C} :
    Commit ℓ M0 k a w k' ↔
      ∃ r, SummaryCommit ℓ (summarize M0 k.J) k.η a w r ∧ k' = ⟨applyPath k.M w, k.J ++ [r], k.η⟩ := by
  have hs : (summarize M0 k.J).M = k.M := hM
  constructor
  · rintro ⟨cre, hex, hcre, hJ, hη⟩
    refine ⟨⟨k.η, cre, w, none⟩, ⟨cre, ?_, hcre, rfl⟩, ?_⟩
    · rw [hs]; exact ⟨hex.1, hex.2.1, rfl⟩
    · obtain ⟨_, _, hM'⟩ := hex
      cases k'; simp only at hJ hη hM'; subst hJ hη hM'; rfl
  · rintro ⟨r, ⟨cre, hex, hcre, rfl⟩, rfl⟩
    rw [hs] at hex
    exact ⟨cre, hex, hcre, rfl, rfl⟩

/-- The sufficiency of a summary: an empty commit is exactly an empty commit read from the summary. -/
theorem emptyCommit_iff_summary (hM : replay M0 k.J = k.M) {a : U} {V : Context E C} {k' : EMState U E C} :
    EmptyCommit M0 k a V k' ↔
      ∃ r, SummaryEmptyCommit (summarize M0 k.J) k.η a V r ∧ k' = ⟨k.M, k.J ++ [r], k.η⟩ := by
  have hs : (summarize M0 k.J).M = k.M := hM
  constructor
  · rintro ⟨cre, ha, hcre, hM', hJ, hη⟩
    refine ⟨⟨k.η, cre, [], some V⟩, ⟨cre, hs ▸ ha, hcre, rfl⟩, ?_⟩
    cases k'; simp only at hM' hJ hη; subst hM' hJ hη; rfl
  · rintro ⟨r, ⟨cre, ha, hcre, rfl⟩, rfl⟩
    exact ⟨cre, hs ▸ ha, hcre, rfl, rfl, rfl⟩

/-- The sufficiency of a summary: the summary after a commit is `summaryStep` of the summary before. -/
theorem summarize_after_commit (hJ : LegalHistory ℓ M0 k.J) {r : Record U E C} :
    summarize M0 (k.J ++ [r]) = summaryStep (summarize M0 k.J) r :=
  summarize_append_single hJ r

/-- The sufficiency of a summary: `Executable` is read from the summary. -/
theorem executable_iff_summary (hM : replay M0 k.J = k.M) {a : U} :
    Executable M0 k a ↔ SummaryExecutable (summarize M0 k.J) a := by
  have hs : (summarize M0 k.J).M = k.M := hM
  have hd : ∀ {cre}, (identities M0 k.J).executor a = some cre →
      (summarize M0 k.J).declarations a = lastDeclaredContext cre k.J := by
    intro cre hcre; simp only [summarize, hcre]; rfl
  constructor
  · rintro ⟨cre, ha, hcre, hV⟩
    refine ⟨cre, hs ▸ ha, hcre, fun V hV' => ?_⟩
    rw [hd hcre] at hV'; rw [hs]; exact hV V hV'
  · rintro ⟨cre, ha, hcre, hV⟩
    refine ⟨cre, hs ▸ ha, hcre, fun V hV' => ?_⟩
    have := hV V (by rw [hd hcre]; exact hV')
    rwa [hs] at this

/-- The sufficiency of a summary: the basis is read from the summary. -/
theorem basis_summary : Basis k = (k.η, (summarize M0 k.J).length) := rfl

end Forward

/-! ## Restore from a summary: restore reads the summary of the prefix -/

/-- Restore from a summary: restore is exactly the state of the prefix's summary at the next generation. -/
theorem restore_iff_summary {k k' : EMState U E C} {i : Nat} :
    Restore M0 k i k' ↔ i ≤ k.J.length ∧ k' = ⟨(summarize M0 (k.J.take i)).M, k.J.take i, k.η + 1⟩ :=
  Iff.rfl

end Entelia.Execution
