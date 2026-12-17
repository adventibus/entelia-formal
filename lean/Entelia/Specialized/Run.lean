/-
  Entelia Typed Program Model — A concrete run (stage concrete run, `spec/specialized.md` the Lean
  formalization of typed programs)

  The Distributed Execution Model run (`Distributed/Run.lean`) read under a Typed Program Model instance
  with two types. Data `d ≠ 0` decode as type `even` or `odd` by parity, with state `d`; `0` is untyped.
  Initial states are those `≤ 9`. Each type's program allows the empty execution and every local
  execution that keeps its type and spawns only typed initial states.

  `A = {1, 3, 2}` (the identities `initial 1`, `initial 3` and `allocated 0 4 2`, the child). Executor
  `0` is outside `A` and does not conform: its read and compute turn `5` (odd) into `6`
  (even). The commit by `0` that creates the child conforms, as conforming run requires. The run
  conforms for `A`, includes an empty commit of `3` and ends with a restore; type stability holds in
  it, the child is created typed (typed creation), and `1`'s data are untouched by `0`'s commit
  (preservation of other executors).
-/

import Entelia.Specialized.Proofs.Guarantees

namespace Entelia.Specialized.Run

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.Distributed.Run
open Entelia.Specialized

/-- `dec`: parity of non-zero data. -/
def dec (d : MaxNat) : Option (Σ _ : Bool, Nat) :=
  let n : Nat := d
  if n = 0 then none else some ⟨n % 2 == 0, n⟩

def typ (d : MaxNat) : Option Bool := (dec d).map Sigma.fst

def tinit (v : MaxNat) : Prop := ∃ τ s0, dec v = some ⟨τ, s0⟩ ∧ s0 ≤ 9

/-- A type's program: `()`, or a local execution that keeps the type and spawns typed
    initial states. -/
def prog (τ : Bool) (Λ : LocalView Nat MaxNat) (w : List (LocalStep Nat MaxNat)) : Prop :=
  w = [] ∨ ∃ r, LocalExecution Entelia.Distributed.Run.ℓ Λ w r ∧
    (∀ Λ', r = some Λ' → typ Λ'.data = some τ) ∧ ∀ v e σ, LocalStep.spawn v e σ ∈ w → tinit v

/-- The instance. -/
@[reducible] def I0 : Instance Nat MaxNat where
  ℓ := Entelia.Distributed.Run.ℓ
  T := Bool
  S _ := Nat
  dec := dec
  Init _ s := s ≤ 9
  program := prog

theorem prog_agree {τ : Bool} {Λ1 Λ2 : LocalView Nat MaxNat} {w : List (LocalStep Nat MaxNat)}
    (h : Λ1.Agree Λ2) (hp : prog τ Λ1 w) : prog τ Λ2 w := by
  rcases hp with hw | ⟨r1, hl1, hty, hsp⟩
  · exact Or.inl hw
  obtain ⟨r2, hl2, hn, ha⟩ := observation_suffices (ℓ := Entelia.Distributed.Run.ℓ) Λ1 Λ2 w r1 h hl1
  refine Or.inr ⟨r2, hl2, fun Λ2' h2 => ?_, hsp⟩
  cases r1 with
  | none => exact absurd (hn.1 rfl) (by rw [h2]; simp)
  | some Λ1' => rw [typ, ← (ha Λ1' Λ2' rfl h2).data]; exact hty Λ1' rfl

/-- The programs satisfy clauses 1–4. -/
theorem wellFormed : I0.WellFormed where
  observable _ _ _ _ h := ⟨prog_agree h, prog_agree h.symm⟩
  legal _ _ _ hB hw := by
    rcases hB with h | ⟨r, hl, _⟩
    · exact absurd h hw
    · exact ⟨r, hl⟩
  typeKept _ _ _ _ hB hl := by
    rcases hB with h | ⟨r, hl', hty, _⟩
    · exact absurd h hl.1
    · exact hty _ (localExecutionPath_unique hl'.2 hl.2)
  childrenTyped _ _ _ _ _ _ hB hs := by
    rcases hB with h | ⟨_, _, _, hsp⟩
    · subst h; cases hs
    · exact hsp _ _ _ hs

/-- `A`: executors `1`, `3` and the child `2`. -/
def A (c : ExecutorIdentity Nat) : Prop := c = cre1 ∨ c = cre3 ∨ c = cre2

theorem initiallyTyped : InitiallyTyped I0 M0 A := by
  intro a d hd hA
  rcases hA with h | h | h
  · cases h
    have : d = 7 := by
      have h7 : M0.2.lookup 1 = some 7 := by decide
      rw [h7] at hd; exact (Option.some.inj hd).symm
    subst this; exact ⟨false, (7 : Nat), rfl, by decide⟩
  · cases h
    have : d = 9 := by
      have h9 : M0.2.lookup 3 = some 9 := by decide
      rw [h9] at hd; exact (Option.some.inj hd).symm
    subst this; exact ⟨false, (9 : Nat), rfl, by decide⟩
  · cases h

/-- Commits before the child's record create no executor of `A`. -/
theorem no_creates {s s' : S} (h : s.k.J.length ≠ 3) : ¬ Creates M0 A s s' := by
  rintro ⟨b, m, _, hA⟩
  rcases hA with hA | hA | hA <;> simp [cre1, cre3, cre2] at hA
  omega

/-! ### Conformance of the commits of `A`, and of the commit creating the child -/

theorem conforming_step2 : ConformingCommit I0 s1 cre1 lw1a := fun r hr => by
  have : s1.right cre1 = some ⟨1, 1, 0, Λ1, 0⟩ := rfl
  rw [this] at hr; cases hr
  exact ⟨false, (7 : Nat), by decide, Or.inr ⟨some Λ1a, localExecution1a, fun Λ' h => by cases h; decide,
    fun v e σ h => by simp [lw1a] at h⟩⟩

theorem conforming_step4 : ConformingCommit I0 s3 cre1 lw1b := fun r hr => by
  have : s3.right cre1 = some ⟨1, 1, 1, Λ1a, 0⟩ := rfl
  rw [this] at hr; cases hr
  exact ⟨false, (7 : Nat), by decide, Or.inr ⟨some Λ1b, localExecution1b, fun Λ' h => by cases h; decide,
    fun v e σ h => by simp [lw1b] at h⟩⟩

theorem conforming_step7 : ConformingCommit I0 s6 cre0 lw0b := fun r hr => by
  have : s6.right cre0 = some ⟨0, 0, 1, Λ0', 1⟩ := rfl
  rw [this] at hr; cases hr
  refine ⟨true, (6 : Nat), by decide, Or.inr ⟨some Λ0b, localExecution0b, fun Λ' h => by cases h; decide,
    fun v e σ h => ?_⟩⟩
  simp [lw0b] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨true, (4 : Nat), by decide, by decide⟩

theorem conforming_step10 : ConformingCommit I0 s9 cre2 lw2 := fun r hr => by
  have : s9.right cre2 = some ⟨2, 2, 0, Λ2, 4⟩ := rfl
  rw [this] at hr; cases hr
  exact ⟨true, (4 : Nat), by decide, Or.inr ⟨some Λ2x, localExecution2.1, fun Λ' h => by cases h; decide,
    fun v e σ h => by simp [lw2] at h⟩⟩

theorem conforming_step13 : ConformingCommit I0 s12 cre2 lw2e := fun r hr => by
  have : s12.right cre2 = some ⟨2, 5, 0, Λ2e, 5⟩ := rfl
  rw [this] at hr; cases hr
  exact ⟨true, (4 : Nat), by decide, Or.inr ⟨none, localExecution2e.1, fun Λ' h => (by cases h),
    fun v e σ h => by simp [lw2e] at h⟩⟩

/-- The empty commit of `3` conforms: its program allows `()`. -/
theorem empty_commit_conforms : ConformingCommit I0 s16 cre3 [] := fun r hr => by
  have : s16.right cre3 = some ⟨3, 4, 0, observe k7 3, 7⟩ := rfl
  rw [this] at hr; cases hr
  exact ⟨false, (9 : Nat), by decide, Or.inl rfl⟩

/-- Executor `0` does not conform: its read and compute turn `5` (odd) into `6` (even). -/
theorem executor0_not_conforming : ¬ ConformingCommit I0 s4 cre0 lw0a := by
  intro h
  obtain ⟨τ, st, hdec, hB⟩ := h ⟨0, 0, 0, Λ0, 1⟩ rfl
  have h5 : dec Λ0.data = some ⟨false, 5⟩ := by decide
  have := hdec.symm.trans h5
  cases this
  rcases hB with h | ⟨r, hl, hty, _⟩
  · simp [lw0a] at h
  · have hr : r = some Λ0' := localExecutionPath_unique hl.2 localExecution0a.2
    have := hty Λ0' hr
    exact absurd this (by decide)

/-- Type changes for the executor outside `A`: `5` is odd, `6` is even. -/
theorem executor0_type_changed : k0.M.2.lookup 0 = some 5 ∧ k3.M.2.lookup 0 = some 6 ∧
    typeOf I0 (5 : MaxNat) = some false ∧ typeOf I0 (6 : MaxNat) = some true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### The conforming run -/

/-- Conformance of a step whose label is not a commit. -/
theorem conforming_of_not_commit {s s' : S} {l : Label Nat Nat Nat Nat MaxNat}
    (h : ∀ cre w x n lw, l ≠ .commit cre w x n lw) :
    ∀ cre w x n lw, l = .commit cre w x n lw → (A cre ∨ Creates M0 A s s') →
      ConformingCommit I0 s cre lw :=
  fun cre w x n lw hl => absurd hl (h cre w x n lw)

theorem conforming_of_conformingCommit {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep Nat MaxNat)}
    (h : ConformingCommit I0 s cre lw) :
    ∀ cre' w' x' n' lw', Label.commit cre w x n lw = .commit cre' w' x' n' lw' →
      (A cre' ∨ Creates M0 A s s') → ConformingCommit I0 s cre' lw' := by
  intro cre' w' x' n' lw' hl _
  cases hl; exact h

theorem conforming_of_outside {s s' : S} {cre : ExecutorIdentity Nat} {w x n : Nat} {lw : List (LocalStep Nat MaxNat)}
    (hA : ¬ A cre) (hl : s.k.J.length ≠ 3) :
    ∀ cre' w' x' n' lw', Label.commit cre w x n lw = .commit cre' w' x' n' lw' →
      (A cre' ∨ Creates M0 A s s') → ConformingCommit I0 s cre' lw' := by
  intro cre' w' x' n' lw' he hc
  cases he
  rcases hc with hc | hc
  · exact absurd hc hA
  · exact absurd hc (no_creates hl)

theorem executor0_not_in_A : ¬ A cre0 := by
  rintro (h | h | h) <;> simp [cre0, cre1, cre3, cre2] at h

/-- The Distributed Execution Model run conforms for `A`, through the restore. -/
theorem run_conforming : ConformingReachable I0 M0 A s20 := by
  exact .step ⟨_, step1, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step2, conforming_of_conformingCommit conforming_step2⟩ <|
    .step ⟨_, step3, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step4, conforming_of_conformingCommit conforming_step4⟩ <|
    .step ⟨_, step5, conforming_of_outside executor0_not_in_A (by decide)⟩ <|
    .step ⟨_, step6, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step7, conforming_of_conformingCommit conforming_step7⟩ <|
    .step ⟨_, step8, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step9, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step10, conforming_of_conformingCommit conforming_step10⟩ <|
    .step ⟨_, step11, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step12, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step13, conforming_of_conformingCommit conforming_step13⟩ <|
    .step ⟨_, step14, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step15, conforming_of_outside executor0_not_in_A (by decide)⟩ <|
    .step ⟨_, step16, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step17, conforming_of_conformingCommit empty_commit_conforms⟩ <|
    .step ⟨_, step18, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step19, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .single ⟨_, step20, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩

/-- The prefix of the run up to the child's transfer. -/
theorem prefix10_conforming : ConformingReachable I0 M0 A s10 :=
  .step ⟨_, step1, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step2, conforming_of_conformingCommit conforming_step2⟩ <|
    .step ⟨_, step3, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step4, conforming_of_conformingCommit conforming_step4⟩ <|
    .step ⟨_, step5, conforming_of_outside executor0_not_in_A (by decide)⟩ <|
    .step ⟨_, step6, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step7, conforming_of_conformingCommit conforming_step7⟩ <|
    .step ⟨_, step8, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .step ⟨_, step9, conforming_of_not_commit fun _ _ _ _ _ => by simp⟩ <|
    .single ⟨_, step10, conforming_of_conformingCommit conforming_step10⟩

/-! ### The guarantees on the run -/

/-- Type stability on the run, after the restore: every executor of `A` decodes with the type of its
    creation. -/
theorem type_stable_after_restore :
    ∀ b c d, (identities M0 s20.k.J).executor b = some c → A c → s20.k.M.2.lookup b = some d →
      ∃ d0 τ s0, creationData M0 s20.k.J c = some d0 ∧ I0.dec d0 = some ⟨τ, s0⟩ ∧ I0.Init τ s0 ∧
        typeOf I0 d = some τ :=
  type_stability (W := Nat) (X := Nat) valid_M0 A wellFormed initiallyTyped s20 run_conforming

/-- Type stability for the live child, before it ends: created with `4`, of type `even`, and its data
    still `even`, although the executor outside `A` that created it changed its own type. -/
theorem child_typed :
    s10.k.M.2.lookup 2 = some 4 ∧ (identities M0 s10.k.J).executor 2 = some cre2 ∧
      ∃ d0 τ s0, creationData M0 s10.k.J cre2 = some d0 ∧ I0.dec d0 = some ⟨τ, s0⟩ ∧
        I0.Init τ s0 ∧ typeOf I0 (4 : MaxNat) = some τ := by
  have hl : s10.k.M.2.lookup 2 = some 4 := by decide
  have hi : (identities M0 s10.k.J).executor 2 = some cre2 := by decide
  exact ⟨hl, hi, type_stability (W := Nat) (X := Nat) valid_M0 A wellFormed initiallyTyped s10 prefix10_conforming 2 cre2 4
    hi (Or.inr (Or.inr rfl)) hl⟩

/-- Typed creation on the run: the child is created by a conforming commit of `0` with the data of its
    local spawn, a typed initial state. -/
theorem child_created :
    ∃ v e σ, LocalStep.spawn v e σ ∈ lw0b ∧ s7.k.M.2.lookup 2 = some v ∧ TypedInitialData I0 v :=
  typed_creation (W := Nat) (X := Nat) (I := I0) (M0 := M0) wellFormed s6 s7 cre0 0 0 1 lw0b step7 conforming_step7 2
    (by decide) (by decide)

/-- Preservation of other executors on the run: the non-conforming commit of `0` leaves `1` with its
identity and data. -/
theorem others_kept : (identities M0 s5.k.J).executor 1 = some cre1 ∧ s5.k.M.2.lookup 1 = some 7 :=
  other_executors_preserved (W := Nat) (X := Nat) (I := I0) (M0 := M0) s4 s5 cre0 0 0 0 lw0a step5 1 cre1 7
    (by decide) (by decide) (by decide)

end Entelia.Specialized.Run
