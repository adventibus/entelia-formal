/-
  Entelia Distributed Execution Model — Proofs: the empty commit and the declared view (preservation of
  executability)

  The empty commit needs only the right: it changes only the journal. The view it records
  is a context of the executor in the journal's names (no lost wakeup), by validity of held views.
-/

import Entelia.Distributed.Proofs.Transport

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-! ## Held views are finite

A proof device, not a definition of the model: the endpoints of every held view form a
finite set, so the view has an Atomic Execution Model context (`AsContext`). Observation gives the
executor's finite set of endpoints; local steps and the renaming after a commit keep finiteness. -/

/-- The endpoints of `Λ` form a finite set. -/
def LocalView.FiniteEndpoints (Λ : LocalView E C) : Prop := ∃ S : FinSet (Endpoint E), ∀ r, r ∈ S ↔ Λ.owned r

theorem exists_asContext_of_finiteEndpoints {Λ : LocalView E C} (h : Λ.FiniteEndpoints) : ∃ V, Λ.AsContext V := by
  obtain ⟨S, hS⟩ := h
  refine ⟨⟨Λ.data, S, ⟨fun r => if r ∈ S then some (Λ.incoming r) else none, ?_⟩⟩, rfl, hS,
    fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨l, hl⟩ := S.finite
    refine ⟨l, fun r hr => hl r ?_⟩
    by_cases h : r ∈ S
    · exact h
    · simp [h] at hr
  · show (if r ∈ S then _ else _) = _; rw [if_pos ((hS r).2 hr)]
  · show (if r ∈ S then _ else _) = _; rw [if_neg (fun h => hr ((hS r).1 h))]

theorem finiteEndpoints_filter {Λ Λ' : LocalView E C} (h : Λ.FiniteEndpoints) (P : Endpoint E → Prop) [DecidablePred P]
    (ho : ∀ r, Λ'.owned r ↔ Λ.owned r ∧ P r) : Λ'.FiniteEndpoints := by
  obtain ⟨S, hS⟩ := h
  refine ⟨⟨fun r => S.mem r && decide (P r), ?_⟩, fun r => ?_⟩
  · obtain ⟨l, hl⟩ := S.finite
    exact ⟨l, fun r hr => hl r (by simp only [Bool.and_eq_true] at hr; exact hr.1)⟩
  · rw [ho, ← hS r]
    show (S.mem r && decide (P r)) = true ↔ S.mem r = true ∧ P r
    simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem finiteEndpoints_applyLocalStep {Λ Λ' : LocalView E C} (h : Λ.FiniteEndpoints) :
    ∀ s : LocalStep E C, applyLocalStep Λ s = some Λ' → Λ'.FiniteEndpoints
  | .compute _, hs => by simp only [applyLocalStep, Option.some.injEq] at hs; subst hs; exact h
  | .write _ _ _, hs => by simp only [applyLocalStep, Option.some.injEq] at hs; subst hs; exact h
  | .read _ _ _, hs => by simp only [applyLocalStep, Option.some.injEq] at hs; subst hs; exact h
  | .spawn _ e σ, hs => by
    simp only [applyLocalStep, Option.some.injEq] at hs; subst hs
    obtain ⟨S, hS⟩ := h
    exact ⟨S.insert ⟨e, σ⟩, fun r => by
      rw [FinSet.mem_insert, hS]; exact Or.comm⟩
  | .duplicate q f σ, hs => by
    simp only [applyLocalStep, Option.some.injEq] at hs; subst hs
    obtain ⟨S, hS⟩ := h
    by_cases hq : q.dual ∈ S
    · refine ⟨(S.insert ⟨f, σ⟩).insert ⟨f, σ.flip⟩, fun r => ?_⟩
      rw [FinSet.mem_insert, FinSet.mem_insert, hS]
      have hq' := (hS _).1 hq
      exact ⟨fun h' => h'.elim (fun h'' => Or.inr ⟨h'', hq'⟩)
          (fun h'' => Or.inl (h''.elim Or.inr Or.inl)),
        fun h' => h'.elim (fun h'' => Or.inr (h''.elim Or.inr Or.inl)) (fun h'' => Or.inl h''.1)⟩
    · refine ⟨S.insert ⟨f, σ⟩, fun r => ?_⟩
      rw [FinSet.mem_insert, hS]
      exact ⟨fun h' => Or.inl (h'.elim Or.inr Or.inl),
        fun h' => h'.elim (fun h'' => h''.elim Or.inr Or.inl)
          (fun h'' => absurd ((hS _).2 h''.2) hq)⟩
  | .transfer p q, hs => by
    simp only [applyLocalStep, Option.some.injEq] at hs; subst hs
    obtain ⟨S, hS⟩ := h
    by_cases hq : q.dual ∈ S
    · exact ⟨S, fun r => by rw [hS]; exact ⟨fun h' => ⟨h', Or.inr ((hS _).1 hq)⟩, And.left⟩⟩
    · refine ⟨S.erase p, fun r => ?_⟩
      rw [FinSet.mem_erase, hS]
      exact ⟨fun h' => ⟨h'.2, Or.inl h'.1⟩,
        fun h' => ⟨h'.2.resolve_right (fun h'' => hq ((hS _).2 h'')), h'.1⟩⟩
  | .close e, hs => by
    simp only [applyLocalStep, Option.some.injEq] at hs; subst hs
    exact finiteEndpoints_filter h (fun r => r.channel ≠ e) (fun _ => Iff.rfl)
  | .terminate, hs => by simp [applyLocalStep] at hs

theorem finiteEndpoints_localExecutionPath {ℓ : C → C → Prop} :
    ∀ (lw : List (LocalStep E C)) (Λ Λ' : LocalView E C), Λ.FiniteEndpoints → LocalExecutionPath ℓ Λ lw (some Λ') → Λ'.FiniteEndpoints
  | [], Λ, Λ', h, hl => by simp only [LocalExecutionPath, Option.some.injEq] at hl; subst hl; exact h
  | s :: lw, Λ, Λ', h, ⟨_, hrest⟩ => by
    cases hap : applyLocalStep Λ s with
    | none => rw [hap] at hrest; cases hrest.2
    | some Λ1 =>
      rw [hap] at hrest
      exact finiteEndpoints_localExecutionPath lw Λ1 Λ' (finiteEndpoints_applyLocalStep h s hap) hrest

theorem finiteEndpoints_viewAfterCommit {Λ' Λ'' : LocalView E C} {ρ : E → E} (h : Λ'.FiniteEndpoints) (hu : ViewAfterCommit ρ Λ' Λ'') :
    Λ''.FiniteEndpoints := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨l, hl⟩ := S.finite
  refine ⟨⟨fun r => l.any (fun r0 => S.mem r0 && decide (renameEndpoint ρ r0 = r)), ⟨l.map (renameEndpoint ρ), ?_⟩⟩,
    fun r => ?_⟩
  · intro r hr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨r0, hm, _, rfl⟩ := hr
    exact List.mem_map.2 ⟨r0, hm, rfl⟩
  · rw [hu.2.1 r]
    show (l.any fun r0 => S.mem r0 && decide (renameEndpoint ρ r0 = r)) = true ↔ _
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r0, _, hm, he⟩; exact ⟨r0, (hS r0).1 hm, he⟩
    · rintro ⟨r0, hm, he⟩; exact ⟨r0, hl r0 ((hS r0).2 hm), (hS r0).2 hm, he⟩

/-- Every held view of a Distributed Execution Model state is finite. -/
def FiniteViewsInvariant (s : DEMState W X U E C) : Prop := ∀ cre r, s.right cre = some r → r.view.FiniteEndpoints

theorem finiteViewsInvariant_step {s s' : DEMState W X U E C} {l : Label W X U E C}
    (h : DEMStep ℓ M0 s l s') (hI : FiniteViewsInvariant s) : FiniteViewsInvariant s' := by
  cases h with
  | @acquire cre w x a _ _ _ _ =>
    intro c r hr
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr
      exact ⟨s.k.M.1.ownedEndpoints a, fun r => ⟨fun h => ownerOf_of_mem_ownedRefs h,
        fun h => mem_ownedRefs h⟩⟩
    · simp only [setAt_ne _ _ hc] at hr; exact hI c r hr
  | @release cre =>
    intro c r hr
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hI c r hr
  | @revoke cre =>
    intro c r hr
    by_cases hc : c = cre
    · subst hc; simp [setAt_self] at hr
    · simp only [setAt_ne _ _ hc] at hr; exact hI c r hr
  | @commit cre w x n obs Λ lw a ρ t rv k' r' hown _ hlx _ _ hN =>
    intro c r hr
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self] at hr; subst hr
      cases rv with
      | none => cases hN
      | some Λ' =>
        obtain ⟨Λ'', hupd, hN⟩ := hN
        cases hN
        exact finiteEndpoints_viewAfterCommit (finiteEndpoints_localExecutionPath lw Λ Λ' (hI c _ hown) hlx.1.2) hupd
    · simp only [setAt_ne _ _ hc] at hr; exact hI c r hr
  | @commitEmpty cre w x n obs Λ _ _ _ hown _ _ _ =>
    intro c r hr
    by_cases hc : c = cre
    · subst hc; simp only [setAt_self, Option.some.injEq] at hr; subst hr
      exact hI c ⟨w, x, n, Λ, obs⟩ hown
    · simp only [setAt_ne _ _ hc] at hr; exact hI c r hr
  | restore => intro c r hr; simp at hr
  | forget => exact hI

theorem finiteViewsInvariant_of_reachable {s : DEMState W X U E C} (h : DEMReachable ℓ M0 s) : FiniteViewsInvariant s := by
  unfold DEMReachable at h
  suffices hs : ∀ s1 s2 : DEMState W X U E C, (distributed ℓ M0).Steps s1 s2 → FiniteViewsInvariant s1 →
      FiniteViewsInvariant s2 from hs _ _ h (fun _ _ hr => by simp [distributedInit] at hr)
  intro s1 s2 hs
  induction hs with
  | refl => exact id
  | step hst _ ih => obtain ⟨_, hst⟩ := hst; exact fun hI => ih (finiteViewsInvariant_step hst hI)

/-- Preservation of executability: the empty commit is accepted under every held right. -/
theorem empty_commit_applicable : EmptyCommitApplicable (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre w x n Λ obs a hR ha
  obtain ⟨hV, _⟩ := relatedInvariant_of_reachable hv hs
  have hdom : a ∈ s.k.M.2.dom := (hV.2.2.2.2.1 a).1 (by rw [ha]; rfl)
  obtain ⟨V, hrep⟩ := exists_asContext_of_finiteEndpoints (finiteViewsInvariant_of_reachable hs cre _ hR)
  exact ⟨_, DEMStep.commitEmpty (k' := ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some V⟩], s.k.η⟩)
    hR ha hrep ⟨cre, hdom, ha, rfl, rfl, rfl⟩⟩

/-- No lost wakeup (the declared view is a context of the executor). -/
theorem held_view_is_context : HeldViewIsContext (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre r a V hr ha hrep
  obtain ⟨hV, hI⟩ := relatedInvariant_of_reachable hv hs
  obtain ⟨_, b, hb, hpriv, hown⟩ := hI cre r hr
  have hba : b = a := hV.2.2.2.2.2.1 b a cre hb ha
  subst hba
  refine ⟨by rw [hrep.1]; exact hpriv, fun p hp => ?_⟩
  have hp' := (hrep.2.1 p).1 hp
  obtain ⟨h1, h2, _⟩ := hown p hp'
  exact ⟨h1, r.view.incoming p, (hrep.2.2 p).1 hp', h2⟩

/-- The view observed at acquisition, as an Atomic Execution Model context, is the executor's context. -/
theorem asContext_observe {k : EMState U E C} {a : U} {d : C} (hd : k.M.2.lookup a = some d) :
    (observe k a).AsContext ⟨d, k.M.1.ownedEndpoints a, incomingPayloads k.M.1 a⟩ := by
  refine ⟨by simp [observe, hd], fun r => ⟨fun h => ownerOf_of_mem_ownedRefs h,
    fun h => mem_ownedRefs h⟩, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : ownerOf k.M r = some a := h
    obtain ⟨hL, ho⟩ := ownerOf_eq_some.1 h'
    show (incomingPayloads k.M.1 a).lookup r = some ((payloadOf k.M r.dual).getD 0)
    simp [incomingPayloads, payloadOf, hL, ho]
  · have h' : ¬ ownerOf k.M r = some a := h
    show (incomingPayloads k.M.1 a).lookup r = none
    unfold incomingPayloads
    by_cases hL : r.channel ∈ k.M.1.L
    · have ho : ¬ k.M.1.o ⟨r, hL⟩ = a := fun ho => h' (ownerOf_eq_some.2 ⟨hL, ho⟩)
      simp [hL, ho]
    · simp [hL]

end Entelia.Distributed
