/-
  Entelia Typed Program Model — Proofs: lemmas on executions, realizations and creation data (stage proofs)
-/

import Entelia.Specialized.Statements

namespace Entelia.Specialized

open Entelia.Foundation Entelia.Execution Entelia.Distributed

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop}

/-- A child keeps the data of its spawn to the end of the execution. -/
theorem path_lookup_spawn {a a' b : U} {v : C} {e : E} {σ : Sign} :
    ∀ {M : RawState4 U E C} {t : List (GlobalStep U E C)} {m : Nat}, ExecutionPath ℓ a M t →
      t[m]? = some (.spawn a' b v e σ) → (applyPath M t).2.lookup b = some v
  | _, [], _, _, h => by simp at h
  | M, t0 :: w, 0, ⟨hl, ha, hw⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨d, hd, hb, _⟩ := hl
    simp only [actor, Option.some.injEq] at ha
    subst ha
    have hba : b ≠ a' := fun h => hb (h ▸ FinMap.mem_dom_iff_exists.2 ⟨_, hd⟩)
    have hb1 : (apply M (.spawn a' b v e σ)).2.lookup b = some v := by simp [apply]
    simp only [applyPath]
    rw [path_lookup_other hw hba (FinMap.mem_dom_iff_exists.2 ⟨_, hb1⟩), hb1]
  | M, t0 :: w, m + 1, ⟨_, _, hw⟩, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [applyPath]
    exact path_lookup_spawn hw h

/-- An execution containing `terminate` ends its actor. -/
theorem path_rede_gone {a a' : U} :
    ∀ {M : RawState4 U E C} {t : List (GlobalStep U E C)}, ExecutionPath ℓ a M t →
      GlobalStep.terminate a' ∈ t → a ∉ (applyPath M t).2.dom
  | _, [], _, h => by simp at h
  | M, t0 :: w, hp, h => by
    rcases List.mem_cons.1 h with rfl | h
    · have ⟨_, ha, _⟩ := hp
      simp only [actor, Option.some.injEq] at ha
      subst ha
      rw [executionPath_terminate_last hp]
      simp [applyPath, apply]
    · simp only [applyPath]
      exact path_rede_gone hp.2.2 h

/-- An identity after an execution is the earlier one or allocated by the execution. -/
theorem idPath_exec_cases {g i : Nat} {b : U} {c : ExecutorIdentity U} :
    ∀ {n : Nat} {ι : Identities U E} {w : List (GlobalStep U E C)},
      (identitiesPath g i n ι w).executor b = some c → ι.executor b = some c ∨ ∃ m, c = .allocated g i m
  | _, _, [], h => Or.inl h
  | n, ι, t :: w, h => by
    simp only [identitiesPath] at h
    rcases idPath_exec_cases h with h1 | h1
    · cases t with
      | spawn a b' v e σ =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · cases h1; exact Or.inr ⟨n, rfl⟩
        · exact Or.inl h1
      | terminate b' =>
        simp only [identitiesStep, updateAt] at h1
        split at h1
        · cases h1
        · exact Or.inl h1
      | compute => exact Or.inl h1
      | write => exact Or.inl h1
      | read => exact Or.inl h1
      | duplicate => exact Or.inl h1
      | transfer => exact Or.inl h1
      | close => exact Or.inl h1
    · exact Or.inr h1

/-- A realized spawn is a local spawn with the same data. -/
theorem realizationWalk_spawn {a a' b : U} {v : C} {e : E} {σ : Sign} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a ρ α lw t ρn → GlobalStep.spawn a' b v e σ ∈ t →
      ∃ e', LocalStep.spawn v e' σ ∈ lw
  | _, _, [], [], _, _, h => by simp at h
  | _, _, [], _ :: _, _, h, _ => by simp [RealizationWalk] at h
  | _, _, _ :: _, [], _, h, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at h
  | ρ, α, s :: lw, t0 :: w, ρn, h, hm => by
    have rest : ∀ {ρ' α'}, RealizationWalk a ρ' α' lw w ρn → GlobalStep.spawn a' b v e σ ∈ w →
        ∃ e', LocalStep.spawn v e' σ ∈ s :: lw := fun hr hw => by
      obtain ⟨e', he'⟩ := realizationWalk_spawn hr hw
      exact ⟨e', List.mem_cons_of_mem _ he'⟩
    rcases List.mem_cons.1 hm with heq | hw
    · cases s with
      | spawn v' e0 σ' =>
        obtain ⟨c, e1, ht, _⟩ := h
        rw [ht] at heq
        cases heq
        exact ⟨e0, List.mem_cons_self⟩
      | compute => obtain ⟨ht, _⟩ := h; rw [ht] at heq; cases heq
      | write => obtain ⟨ht, _⟩ := h; rw [ht] at heq; cases heq
      | read => obtain ⟨ht, _⟩ := h; rw [ht] at heq; cases heq
      | duplicate => obtain ⟨_, _, ht, _⟩ := h; rw [ht] at heq; cases heq
      | transfer => obtain ⟨_, ht, _⟩ := h; rw [ht] at heq; cases heq
      | close => obtain ⟨ht, _⟩ := h; rw [ht] at heq; cases heq
      | terminate => obtain ⟨ht, _⟩ := h; rw [ht] at heq; cases heq
    · cases s with
      | spawn => obtain ⟨_, _, _, hr⟩ := h; exact rest hr hw
      | compute => exact rest h.2 hw
      | write => exact rest h.2 hw
      | read => exact rest h.2 hw
      | duplicate => obtain ⟨_, _, _, hr⟩ := h; exact rest hr hw
      | transfer => obtain ⟨_, _, hr⟩ := h; exact rest hr hw
      | close => exact rest h.2 hw
      | terminate => exact rest h.2 hw

/-- A local `terminate` is realized by `terminate` of the actor. -/
theorem realizationWalk_terminate {a : U} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
      {ρn : E → E}, RealizationWalk a ρ α lw t ρn → LocalStep.terminate ∈ lw → GlobalStep.terminate a ∈ t
  | _, _, [], _, _, _, h => by simp at h
  | _, _, _ :: _, [], _, h, _ => by cases ‹LocalStep E C› <;> simp [RealizationWalk] at h
  | ρ, α, s :: lw, t0 :: w, ρn, h, hm => by
    have rest : ∀ {ρ' α'}, RealizationWalk a ρ' α' lw w ρn → LocalStep.terminate ∈ lw →
        GlobalStep.terminate a ∈ t0 :: w := fun hr hw =>
      List.mem_cons_of_mem _ (realizationWalk_terminate hr hw)
    rcases List.mem_cons.1 hm with rfl | hw
    · obtain ⟨ht, _⟩ := h; rw [ht]; exact List.mem_cons_self
    · cases s with
      | spawn => obtain ⟨_, _, _, hr⟩ := h; exact rest hr hw
      | compute => exact rest h.2 hw
      | write => exact rest h.2 hw
      | read => exact rest h.2 hw
      | duplicate => obtain ⟨_, _, _, hr⟩ := h; exact rest hr hw
      | transfer => obtain ⟨_, _, hr⟩ := h; exact rest hr hw
      | close => exact rest h.2 hw
      | terminate => exact rest h.2 hw

/-- A local execution that ends the executor contains `terminate`. -/
theorem localExecutionPath_none_terminate :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)}, LocalExecutionPath ℓ Λ w none → LocalStep.terminate ∈ w
  | _, [], h => by simp [LocalExecutionPath] at h
  | Λ, s :: w, ⟨_, h⟩ => by
    cases hs : applyLocalStep Λ s with
    | none =>
      cases s <;> simp [applyLocalStep] at hs
      exact List.mem_cons_self
    | some Λ' =>
      rw [hs] at h
      exact List.mem_cons_of_mem _ (localExecutionPath_none_terminate h)

/-- The result of a local execution is determined. -/
theorem localExecutionPath_unique :
    ∀ {Λ : LocalView E C} {w : List (LocalStep E C)} {r1 r2 : Option (LocalView E C)},
      LocalExecutionPath ℓ Λ w r1 → LocalExecutionPath ℓ Λ w r2 → r1 = r2
  | _, [], _, _, h1, h2 => by simp only [LocalExecutionPath] at h1 h2; rw [h1, h2]
  | Λ, s :: w, _, _, ⟨_, h1⟩, ⟨_, h2⟩ => by
    cases hs : applyLocalStep Λ s with
    | none => rw [hs] at h1 h2; rw [h1.2, h2.2]
    | some Λ' => rw [hs] at h1 h2; exact localExecutionPath_unique h1 h2

/-- Creation data are kept when records are appended. -/
theorem creationData_append {M0 : RawState4 U E C} {J : List (Record U E C)} {c : ExecutorIdentity U} {d : C}
    (J2 : List (Record U E C)) (h : creationData M0 J c = some d) : creationData M0 (J ++ J2) c = some d := by
  cases c with
  | initial a => exact h
  | allocated g i n =>
    simp only [creationData] at h ⊢
    cases hj : J[i - 1]? with
    | none => rw [hj] at h; cases h
    | some j =>
      rw [hj] at h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
      exact h

end Entelia.Specialized
