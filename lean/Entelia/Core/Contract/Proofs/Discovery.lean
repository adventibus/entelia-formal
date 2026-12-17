/-
  Entelia-Core — Proofs: discovery (`spec/core.md`: the registry contract, discovery by lookup/R-5′)

  In the registry's lookup commit the effect steps are the dup across the entry `q` and the
  transfer of its new end `g` over `cb`. The dup gives `ḡ` to the owner of `q̄` at that step
  and the transfer gives `g` to the owner of `c̄b` at that step; under the no-later-move
  condition both stay. `g`'s channel is allocated in the commit, so it is not live before it.
-/

import Entelia.Core.Contract.Proofs.Counterparts

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- The registry contract, discovery by lookup and discovery of a retained peer (`DiscoveryCorrectness`). -/
theorem discovery_correctness {N K : Type} (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (R : Registry.Role N K E Msg) : DiscoveryCorrectness (W := W) ℓ M0 R := by
  intro tr creR j Λ lw m cb g S n i i' q f σ creA creP hrun hcan hcom _ hlook hi hi' hiS hi'S hno
    hA hP
  obtain ⟨cA, hAid, hAown⟩ := hA
  obtain ⟨cP, hPid, hPown⟩ := hP
  obtain ⟨st, w, x, n', r, hj, hl, _, -⟩ := hcom
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  rw [← hpre, ← hpost]
  rw [← hpre] at hAid hAown hPid hPown
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨_, _, a, _, t, _, hR, ha, hrp, hPn, hcom⟩ := cemStep_commit_realization hstep hne
  have hc : CanonicalNames x n' 1 lw := hcan st (List.mem_of_getElem? hj) w x n' lw hl _ hR
  have hreal := rpath_realizes hrp hc hPn
  obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
  have hV : ValidE ℓ M0 st.pre.k := by
    rw [hpre]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 j))
  have hV' : ValidE ℓ M0 st.post.k := by
    rw [hpost]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 (j + 1)))
  -- the effect steps: the dup at `i` and the transfer of `g = ⟨f, σ⟩` at `i'`
  obtain ⟨_, -, i0, j0, q0, f0, σ0, hd0, -, hx0, -, hS0⟩ := hlook
  have hii : i = i0 := by
    rcases (hS0 i).1 hiS with h0 | h0
    · exact h0
    · rw [h0, hx0] at hi; cases hi
  have hjj : i' = j0 := by
    rcases (hS0 i').1 hi'S with h0 | h0
    · rw [h0, hd0] at hi'; cases hi'
    · exact h0
  have hg : g = ⟨f, σ⟩ := by
    have h1 := hi'
    rw [hjj, hx0] at h1
    have h2 := hi
    rw [hii, hd0] at h2
    simp only [Option.some.injEq, LocalStep.transfer.injEq, LocalStep.duplicate.injEq] at h1 h2
    rw [← h1.1, h2.2.1, h2.2.2]
  -- only the transfer at `i'` moves an endpoint of the condition, and only `g`
  have hmoves : ∀ rr ∈ [q.dual, cb.dual, g, g.dual], ∀ (mm : Nat) (t0 : GlobalStep U E C),
      t[mm]? = some t0 → GlobalStepMoves rr t0 → mm = i' ∧ rr = g := by
    intro rr hrr mm t0 ht hm
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal ht
    have hmv := realizes_moves hrz hm
    by_cases hS : mm ∈ S
    · rcases (hS0 mm).1 hS with h0 | h0
      · rw [h0, hd0] at hsl; cases hsl; simp [Moves] at hmv
      · rw [h0, ← hjj, hi'] at hsl; cases hsl
        simp only [Moves] at hmv
        exact ⟨h0.trans hjj.symm, hmv.symm⟩
    · exact absurd hmv (hno mm sl hsl hS rr hrr)
  have hnoclose : ∀ rr ∈ [q.dual, cb.dual, g, g.dual], ∀ t0 ∈ t, t0 ≠ .close rr.channel := by
    intro rr hrr t0 ht0 heq
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
    obtain ⟨h1, -⟩ := hmoves rr hrr mm t0 hmm (by rw [heq]; exact rfl)
    rw [h1] at hmm
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal hmm
    rw [hi'] at hsl
    cases hsl
    obtain ⟨_, hx⟩ := hrz
    rw [heq] at hx
    cases hx
  obtain ⟨t0, ht0, c0, hc0⟩ := hreal.2 _ _ hi
  rw [hc0] at ht0
  -- `g`'s channel is allocated at `i`, so it is no endpoint live before the commit
  have hfresh : ∀ rr ∈ [q.dual, cb.dual, g, g.dual], ∀ c, ownerOf st.pre.k.M rr = some c →
      rr.channel ≠ f := fun rr hrr c hc' h =>
    alloc_ne_live hw ⟨c, hc'⟩ (hnoclose rr hrr) ht0 h.symm
  have hlive : ∀ rr ∈ [q.dual, cb.dual, g, g.dual], ∀ c, ownerOf st.pre.k.M rr = some c →
      ∀ t1 ∈ t, ¬ GlobalStepMoves rr t1 := by
    intro rr hrr c hc' t1 ht1 hm
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht1
    obtain ⟨-, hre⟩ := hmoves rr hrr mm t1 hmm hm
    exact hfresh rr hrr c hc' (by rw [hre, hg])
  have hqm : q.dual ∈ [q.dual, cb.dual, g, g.dual] := by simp
  have hbm : cb.dual ∈ [q.dual, cb.dual, g, g.dual] := by simp
  have hgm : g ∈ [q.dual, cb.dual, g, g.dual] := by simp
  have hgdm : g.dual ∈ [q.dual, cb.dual, g, g.dual] := by simp
  -- `ḡ`: the dup across `q` gives it to the owner of `q̄`
  have hPkeep := hlive _ hqm cP hPown
  obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
  have hpref : ownerOf (applyPath st.pre.k.M (t.take i)) q.dual = some cP :=
    ownerOf_keep_path hpre1 hPown (fun t1 h => hPkeep t1 (List.mem_of_mem_take h))
  obtain ⟨_, _, hpeer, hfL⟩ := duplicate_legal_owners hleg
  rw [hpref] at hpeer
  cases hpeer
  have hgd1 : ownerOf (apply (applyPath st.pre.k.M (t.take i)) (.duplicate a cP q f σ)) g.dual =
      some cP := by
    rw [hg]
    show ownerOf _ ⟨f, σ.flip⟩ = some cP
    rw [ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, newOwner_flip]
  have hgdend : ownerOf st.post.k.M g.dual = some cP := by
    rw [hM, hsplit]
    refine ownerOf_keep_path hrest hgd1 (fun t1 ht1 hm => ?_)
    obtain ⟨mm, -, hmm⟩ := mem_drop_index ht1
    obtain ⟨-, hre⟩ := hmoves _ hgdm mm t1 hmm hm
    rw [hg] at hre
    exact endpoint_ne_flip f σ hre
  -- `g`: the transfer over `cb` gives it to the owner of `c̄b`
  have hAkeep := hlive _ hbm cA hAown
  obtain ⟨t2, ht2, c2, hc2⟩ := hreal.2 _ _ hi'
  rw [hc2] at ht2
  obtain ⟨hpre2, hleg2, hrest2, hsplit2⟩ := path_split hw ht2
  have hpref2 : ownerOf (applyPath st.pre.k.M (t.take i')) cb.dual = some cA :=
    ownerOf_keep_path hpre2 hAown (fun t1 h => hAkeep t1 (List.mem_of_mem_take h))
  obtain ⟨hgL, hpeer2⟩ := transfer_legal_target hleg2
  rw [hpref2] at hpeer2
  cases hpeer2
  have hg1 : ownerOf (apply (applyPath st.pre.k.M (t.take i')) (.transfer g cb cA)) g = some cA := by
    rw [ownerOf_apply_transfer hgL, if_pos rfl]
  have hgend : ownerOf st.post.k.M g = some cA := by
    rw [hM, hsplit2]
    refine ownerOf_keep_path hrest2 hg1 (fun t1 ht1 hm => ?_)
    obtain ⟨mm, hmm1, hmm⟩ := mem_drop_index ht1
    obtain ⟨h1, -⟩ := hmoves _ hgm mm t1 hmm hm
    omega
  have hAend : ownerOf st.post.k.M cb.dual = some cA := by
    rw [hM]; exact ownerOf_keep_path hw hAown hAkeep
  have hPend : ownerOf st.post.k.M q.dual = some cP := by
    rw [hM]; exact ownerOf_keep_path hw hPown hPkeep
  obtain ⟨-, hAid'⟩ := commit_owner_keep hV hV' ha ⟨_, ⟨‹_›, hw, hM⟩, ‹_›, hJ, ‹_›⟩ hAid
    (fun _ => hAend) hAown
  obtain ⟨-, hPid'⟩ := commit_owner_keep hV hV' ha ⟨_, ⟨‹_›, hw, hM⟩, ‹_›, hJ, ‹_›⟩ hPid
    (fun _ => hPend) hPown
  refine ⟨⟨cA, hAid', hgend⟩, ⟨cP, hPid', hgdend⟩, fun hfs => ?_⟩
  -- not live before: otherwise it would have an owner, and the dup at `i` could not allocate it
  have hgown : ownerOf st.pre.k.M g = some (st.pre.k.M.1.o ⟨g, hfs⟩) := ownerOf_eq_some.2 ⟨hfs, rfl⟩
  exact hfresh g hgm _ hgown (by rw [hg])

end Entelia.Core
