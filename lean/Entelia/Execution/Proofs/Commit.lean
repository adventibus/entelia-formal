/-
  Entelia EM — Proofs: one commit (stage E-L3): E-T1 and E-D1.
-/

import Entelia.Execution.Proofs.Exec

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- Identities after appending a record are those of replaying its steps. -/
theorem idsFrom_append_single (j : Record U E C) :
    ∀ (J : List (Record U E C)) (i : Nat) (ι : Ids U E),
      idsFrom i ι (J ++ [j]) = idPath j.gen (i + J.length) 1 (idsFrom i ι J) j.steps
  | [], i, ι => by simp [idsFrom]
  | j0 :: J, i, ι => by
    simp only [List.cons_append, idsFrom, List.length_cons]
    rw [idsFrom_append_single j J (i + 1)]
    congr 1; omega

theorem ids_append_single (J : List (Record U E C)) (j : Record U E C) :
    ids M0 (J ++ [j]) = idPath j.gen (J.length + 1) 1 (ids M0 J) j.steps := by
  unfold ids; rw [idsFrom_append_single]; congr 1; omega

theorem ids_commit {k k' : EState U E C} {w : List (TStep U E C)}
    {cre : Cre U} (hJ : k'.J = k.J ++ [⟨k.η, cre, w, none⟩]) :
    ids M0 k'.J = idPath k.η (k.J.length + 1) 1 (ids M0 k.J) w := by
  rw [hJ, ids_append_single]

theorem e_T1 : E_T1 ℓ M0 := by
  intro k k' a w ⟨cre, ⟨_, hw, hM⟩, _, hJ, _⟩
  rw [ids_commit (M0 := M0) hJ]
  refine ⟨fun b hb hb' => ?_, fun e he he' hs hd => ?_, rfl⟩
  · rw [hM] at hb'; exact path_ids_exec hw hb hb'
  · rw [hM] at he'
    refine path_ids_chan hw he he' fun t ht hal => ?_
    cases t with
    | spawn a' c v f σ => simp only [Allocates] at hal; subst hal; exact hs a' c v σ ht
    | dup a' c q f σ => simp only [Allocates] at hal; subst hal; exact hd a' c q σ ht
    | _ => exact hal

theorem e_E1 : E_E1 ℓ M0 := by
  intro k k' a w ⟨cre, ⟨_, hw, hM⟩, _, hJ, _⟩ c hc hcd
  rw [hM, ids_commit (M0 := M0) hJ]
  refine ⟨path_lookup_other hw hc hcd, fun p hp => ⟨path_owner_keep hw hc hp,
    path_ids_chan_other hc hw hp, ?_, fun hpd => path_payload_both hc hw hp hpd⟩⟩
  have hL : p.channel ∈ k.M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
    (payloadOf_isSome (p := p.dual) |>.2 (by rw [Endpoint.dual_channel]; exact hL))
  obtain ⟨x, hx⟩ := path_payload_grow hc hw hp hu
  exact ⟨u, x, hu, hx⟩

end Entelia.Execution
