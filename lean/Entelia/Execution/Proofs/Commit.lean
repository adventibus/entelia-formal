/-
  Entelia Atomic Execution Model — Proofs: one commit (stage step lemmas): identity across a commit and
  replay correctness.
-/

import Entelia.Execution.Proofs.Execution

namespace Entelia.Execution

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]
variable {ℓ : C → C → Prop} {M0 : RawState4 U E C}

/-- Identities after appending a record are those of replaying its steps. -/
theorem identitiesFrom_append_single (j : Record U E C) :
    ∀ (J : List (Record U E C)) (i : Nat) (ι : Identities U E),
      identitiesFrom i ι (J ++ [j]) = identitiesPath j.generation (i + J.length) 1 (identitiesFrom i ι J) j.steps
  | [], i, ι => by simp [identitiesFrom]
  | j0 :: J, i, ι => by
    simp only [List.cons_append, identitiesFrom, List.length_cons]
    rw [identitiesFrom_append_single j J (i + 1)]
    congr 1; omega

theorem identities_append_single (J : List (Record U E C)) (j : Record U E C) :
    identities M0 (J ++ [j]) = identitiesPath j.generation (J.length + 1) 1 (identities M0 J) j.steps := by
  unfold identities; rw [identitiesFrom_append_single]; congr 1; omega

theorem identities_commit {k k' : EMState U E C} {w : List (GlobalStep U E C)}
    {cre : ExecutorIdentity U} (hJ : k'.J = k.J ++ [⟨k.η, cre, w, none⟩]) :
    identities M0 k'.J = identitiesPath k.η (k.J.length + 1) 1 (identities M0 k.J) w := by
  rw [hJ, identities_append_single]

theorem commit_identities : CommitIdentities ℓ M0 := by
  intro k k' a w ⟨cre, ⟨_, hw, hM⟩, _, hJ, _⟩
  rw [identities_commit (M0 := M0) hJ]
  refine ⟨fun b hb hb' => ?_, fun e he he' hs hd => ?_, rfl⟩
  · rw [hM] at hb'; exact path_identities_executor hw hb hb'
  · rw [hM] at he'
    refine path_identities_channel hw he he' fun t ht hal => ?_
    cases t with
    | spawn a' c v f σ => simp only [Allocates] at hal; subst hal; exact hs a' c v σ ht
    | duplicate a' c q f σ => simp only [Allocates] at hal; subst hal; exact hd a' c q σ ht
    | _ => exact hal

theorem context_monotonicity : ContextMonotonicity ℓ M0 := by
  intro k k' a w ⟨cre, ⟨_, hw, hM⟩, _, hJ, _⟩ c hc hcd
  rw [hM, identities_commit (M0 := M0) hJ]
  refine ⟨path_lookup_other hw hc hcd, fun p hp => ⟨path_owner_keep hw hc hp,
    path_identities_channel_other hc hw hp, ?_, fun hpd => path_payload_both hc hw hp hpd⟩⟩
  have hL : p.channel ∈ k.M.1.L := ownerOf_isSome.1 (by rw [hp]; rfl)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1
    (payloadOf_isSome (p := p.dual) |>.2 (by rw [Endpoint.dual_channel]; exact hL))
  obtain ⟨x, hx⟩ := path_payload_grow hc hw hp hu
  exact ⟨u, x, hu, hx⟩

end Entelia.Execution
