/-
  Entelia Distributed Execution Model — Proofs: realization under larger arrivals (`spec/distributed.md`:
  commutation of commits, reads and writes do not commute)

  A realization of a local execution from arrivals `α` at a state is, with its reads shifted,
  a realization after another executor's writes from `α` plus what those writes add to each
  endpoint's dual (`realizeWith_after_writes`).
-/

import Entelia.Execution.Proofs.WriteCommutation
import Entelia.Distributed.Arrivals
import Entelia.Distributed.Proofs.OtherCommits

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

/-! ## Realization under larger arrivals -/

/-- Arrivals `α` increased, at each local endpoint `p`, by the shift `Δ` at the resource its
    reads take from: the dual of `p` renamed by `ρ`. -/
def shiftedArrivals (α : Endpoint E → C) (Δ : Endpoint E → C) (ρ : E → E) : Endpoint E → C :=
  fun p => α p + Δ (renameEndpoint ρ p).dual

theorem zeroAt_shiftedArrivals {α Δ : Endpoint E → C} {ρ : E → E} {e e' : E}
    (h0 : Δ ⟨e', .pos⟩ = 0 ∧ Δ ⟨e', .neg⟩ = 0) :
    zeroAt (shiftedArrivals α Δ ρ) e = shiftedArrivals (zeroAt α e) Δ (setAt ρ e e') := by
  funext r
  simp only [zeroAt, shiftedArrivals, renameEndpoint, setAt]
  by_cases hr : r.channel = e
  · obtain ⟨c, s⟩ := r
    simp only at hr; subst hr
    cases s
    · simp [Endpoint.dual, Sign.flip, h0.2]
    · simp [Endpoint.dual, Sign.flip, h0.1]
  · simp [hr]

/-- **A realization under larger arrivals.** A realization walk with arrivals `α` is one with
    the arrivals increased by `Δ` at the resources it reads, with each read keeping `Δ` more as
    remainder, provided the walk allocates no channel `Δ` shifts. -/
theorem realizationWalk_shift {a : U} {Δ : Endpoint E → C} :
    ∀ {ρ : E → E} {α : Endpoint E → C} {lw : List (LocalStep E C)} {w : List (GlobalStep U E C)} {ρn : E → E},
      RealizationWalk a ρ α lw w ρn → (∀ t ∈ w, KeepsShift Δ t) →
      RealizationWalk a ρ (shiftedArrivals α Δ ρ) lw (shiftReads Δ w) ρn
  | _, _, [], [], _, h, _ => h
  | _, _, [], _ :: _, _, h, _ => h.elim
  | _, _, _ :: _, [], _, h, _ => by cases ‹LocalStep E C› <;> exact h.elim
  | ρ, α, s :: lw, t :: w, ρn, h, hk => by
    have hk' : ∀ t' ∈ w, KeepsShift Δ t' := fun t' ht' => hk t' (List.mem_cons_of_mem _ ht')
    show RealizationWalk a ρ (shiftedArrivals α Δ ρ) (s :: lw) (shiftStep Δ t :: shiftReads Δ w) ρn
    cases s with
    | compute d' =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | write p d v =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | read p u v =>
      obtain ⟨rfl, hw⟩ := h
      refine ⟨?_, realizationWalk_shift hw hk'⟩
      simp only [shiftStep, shiftedArrivals, CommMonoid.add_assoc]
    | spawn v e σ =>
      obtain ⟨c, e', rfl, hw⟩ := h
      have h0 : KeepsShift Δ (GlobalStep.spawn a c v e' σ : GlobalStep U E C) := hk _ (List.mem_cons_self ..)
      refine ⟨c, e', rfl, ?_⟩
      rw [zeroAt_shiftedArrivals h0]
      exact realizationWalk_shift hw hk'
    | duplicate q f σ =>
      obtain ⟨c, f', rfl, hw⟩ := h
      have h0 : KeepsShift Δ (GlobalStep.duplicate a c (renameEndpoint ρ q) f' σ : GlobalStep U E C) :=
        hk _ (List.mem_cons_self ..)
      refine ⟨c, f', rfl, ?_⟩
      rw [zeroAt_shiftedArrivals h0]
      exact realizationWalk_shift hw hk'
    | transfer p q =>
      obtain ⟨c, rfl, hw⟩ := h
      exact ⟨c, rfl, realizationWalk_shift hw hk'⟩
    | close e =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩
    | terminate =>
      obtain ⟨rfl, hw⟩ := h
      exact ⟨rfl, realizationWalk_shift hw hk'⟩

/-- **A commit after a writer.** An execution `wB` of `b` realizing the local execution `lw`
    with arrivals `α`, and an execution `wA` of `a` that, on the channels both touch, only writes
    (while `wB` only reads and writes there), as in `writes_commute`. After `wA`, `lw` is realized
    with the arrivals increased by what `wA` writes to the dual of each endpoint, by `wB` with each
    read keeping those writes as remainder; and that state is the one `wA` reaches after `wB`. -/
theorem realizeWith_after_writes {ℓ : C → C → Prop} {a b : U} {D1 D2 : Domain U E}
    [DecidablePred D1.channels] [DecidablePred D2.channels] [DecidablePred D1.executors] [DecidablePred D2.executors]
    {M : RawState4 U E C} {wA wB : List (GlobalStep U E C)} {α : Endpoint E → C} {lw : List (LocalStep E C)}
    {ρ : E → E}
    (hxA : ExecutionPath ℓ a M wA) (hR : RealizeWith ℓ M α b lw wB ρ)
    (hsA : ∀ (k : Nat) t, wA[k]? = some t → (footprint (applyPath M (wA.take k)) t).Subset D1)
    (hsB : ∀ (k : Nat) t, wB[k]? = some t → (footprint (applyPath M (wB.take k)) t).Subset D2)
    (hex : ∀ x, D1.executors x → ¬ D2.executors x)
    (hwA : ∀ t ∈ wA, ∀ c, D1.channels c → D2.channels c → Touches t c → IsWrite t)
    (hwB : ∀ t ∈ wB, ∀ c, D1.channels c → D2.channels c → Touches t c → ReadsOrWrites t) :
    RealizeWith ℓ (applyPath M wA) (fun p => α p + writesTo p.dual wA) b lw
        (shiftReads (fun p => writesTo p wA) wB) ρ ∧
      ExecutionPath ℓ a (applyPath M wB) wA ∧
      applyPath (applyPath M wA) (shiftReads (fun p => writesTo p wA) wB) = applyPath (applyPath M wB) wA := by
  obtain ⟨hW, hne, hxB, -⟩ := hR
  obtain ⟨hxB', hxA', heq⟩ := writes_commute hxA hxB hsA hsB hex hwA hwB
  have hW' := realizationWalk_shift hW (keepsShift_writes hsA hsB hwB)
  have hα : shiftedArrivals α (fun p => writesTo p wA) id = fun p => α p + writesTo p.dual wA := by
    funext p; cases p; rfl
  rw [hα] at hW'
  refine ⟨⟨hW', ?_, hxB', rfl⟩, hxA', heq⟩
  intro h
  exact hne (List.map_eq_nil_iff.1 h)

end Entelia.Distributed
