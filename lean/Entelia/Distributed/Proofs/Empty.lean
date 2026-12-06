/-
  Entelia DEM — Proofs: the empty commit and the declared view (D12)

  The empty commit needs only the right: it changes only the journal. The view it records
  is a context of the executor in the journal's names (D-W), by D-4.
-/

import Entelia.Distributed.Proofs.Transport

namespace Entelia.Distributed

open Entelia.Foundation Entelia.Execution

set_option linter.unusedSectionVars false

variable {W X U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- D12: the empty commit is accepted under every held right. -/
theorem d_T_empty : D_T_empty (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre w x n Λ obs a V hR ha hrep
  obtain ⟨hV, _⟩ := reachD_simInv hv hs
  have hdom : a ∈ s.k.M.2.dom := (hV.2.2.2.2.1 a).1 (by rw [ha]; rfl)
  exact ⟨_, DStepL.commitEmpty (k' := ⟨s.k.M, s.k.J ++ [⟨s.k.η, cre, [], some V⟩], s.k.η⟩)
    hR ha hrep ⟨cre, hdom, ha, rfl, rfl, rfl⟩⟩

/-- D-W (the declared view is a context of the executor). -/
theorem d_W : D_W (W := W) (X := X) ℓ M0 := by
  intro hv s hs cre r a V hr ha hrep
  obtain ⟨hV, hI⟩ := reachD_simInv hv hs
  obtain ⟨_, b, hb, hpriv, hown⟩ := hI cre r hr
  have hba : b = a := hV.2.2.2.2.2.1 b a cre hb ha
  subst hba
  refine ⟨by rw [hrep.1]; exact hpriv, fun p hp => ?_⟩
  have hp' := (hrep.2.1 p).1 hp
  obtain ⟨h1, h2, _⟩ := hown p hp'
  exact ⟨h1, r.view.inc p, (hrep.2.2 p).1 hp', h2⟩

/-- The view observed at acquisition, as an EM context, is the executor's context. -/
theorem rep_observe {k : EState U E C} {a : U} {d : C} (hd : k.M.2.lookup a = some d) :
    (observe k a).Rep ⟨d, k.M.1.ownedRefs a, incomingRefs k.M.1 a⟩ := by
  refine ⟨by simp [observe, hd], fun r => ⟨fun h => ownerOf_of_mem_ownedRefs h,
    fun h => mem_ownedRefs h⟩, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : ownerOf k.M r = some a := h
    obtain ⟨hL, ho⟩ := ownerOf_eq_some.1 h'
    show (incomingRefs k.M.1 a).lookup r = some ((payloadOf k.M r.dual).getD 0)
    simp [incomingRefs, payloadOf, hL, ho]
  · have h' : ¬ ownerOf k.M r = some a := h
    show (incomingRefs k.M.1 a).lookup r = none
    unfold incomingRefs
    by_cases hL : r.chan ∈ k.M.1.L
    · have ho : ¬ k.M.1.o ⟨r, hL⟩ = a := fun ho => h' (ownerOf_eq_some.2 ⟨hL, ho⟩)
      simp [hL, ho]
    · simp [hL]

end Entelia.Distributed
