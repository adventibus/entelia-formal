/-
  Entelia-Core — Proofs: historical delivery correctness (`spec/core.md`: environment statements environment
  delivery)

  The delivery commit allocates `d` by a dup across `r` (inheritance, substitution) or across
  `g` (Self, framing). The dup gives the far new end to the owner of the endpoint's dual at
  that step; nothing in the commit moves `r̄` or `d̄`, so `d̄` ends with the owner of `r̄` (or
  with `A`). Every move of `d` is a transfer over `g`, which gives `d` to the owner of `ḡ`;
  if nothing moves `ḡ`, that is its owner at the commit.
-/

import Entelia.Core.Contract.Proofs.Counterparts

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

/-! ## Transfers over one channel -/

section Path

variable {U E0 X C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
  {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

/-- If every move of `d` is a transfer over `g`, and nothing moves `ḡ`, the owner of `ḡ` keeps
    receiving `d`: once it holds `d`, it holds it at the end. -/
theorem ownerOf_track_path {a : U} {d g : Endpoint E} {cB : U} {t : List (GlobalStep U E C)} :
    ∀ {M : RawState4 U E C}, ExecutionPath ℓ a M t → ownerOf M d = some cB →
      ownerOf M g.dual = some cB → (∀ t0 ∈ t, ¬ GlobalStepMoves g.dual t0) →
      (∀ t0 ∈ t, GlobalStepMoves d t0 → ∃ c', t0 = .transfer d g c') →
      ownerOf (applyPath M t) d = some cB := by
  induction t with
  | nil => intro M _ h _ _ _; exact h
  | cons t0 w ih =>
    intro M hp hd hg hng hmd
    obtain ⟨hl, _, hw⟩ := hp
    have hg' := ownerOf_keep_step hl hg (hng t0 List.mem_cons_self)
    refine ih hw ?_ hg' (fun t1 ht1 => hng t1 (List.mem_cons_of_mem _ ht1))
      (fun t1 ht1 => hmd t1 (List.mem_cons_of_mem _ ht1))
    cases t0 with
    | transfer p q b =>
      by_cases hx : p = d
      · obtain ⟨c', hc'⟩ := hmd _ List.mem_cons_self hx
        simp only [GlobalStep.transfer.injEq] at hc'
        obtain ⟨-, hq, hb⟩ := hc'
        subst hx; subst hq; subst hb
        obtain ⟨hpL, hpeer⟩ := transfer_legal_target hl
        rw [hg] at hpeer
        cases hpeer
        rw [ownerOf_apply_transfer hpL, if_pos rfl]
      · exact ownerOf_keep_step hl hd hx
    | close e =>
      by_cases hx : e = d.channel
      · obtain ⟨c', hc'⟩ := hmd _ List.mem_cons_self hx
        cases hc'
      · exact ownerOf_keep_step hl hd hx
    | compute => exact ownerOf_keep_step hl hd id
    | write => exact ownerOf_keep_step hl hd id
    | read => exact ownerOf_keep_step hl hd id
    | spawn => exact ownerOf_keep_step hl hd id
    | duplicate => exact ownerOf_keep_step hl hd id
    | terminate => exact ownerOf_keep_step hl hd id

end Path

section Delivery

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- A non-empty commit of a Core run with canonical names: its actor, its realization in
    actual names, its Atomic Execution Model commit, and the validity of the states around it. -/
theorem coreRun_commit_realization {ℓ : C → C → Prop} {M0 : RawState4 U E C}
    {tr : List (TraceStep W X U E C)} {j : Nat} {cre : ExecutorIdentity U} {Λ : LocalView E C}
    {lw : List (LocalStep E C)} (hrun : RunHypotheses ℓ M0 tr) (hcan : CanonicalNamesFor cre tr)
    (hcom : CommitsAt tr j cre Λ lw) (hne : lw ≠ []) :
    ∃ a t, (identities M0 (stateAt M0 tr j).k.J).executor a = some cre ∧
      ExecutionPath ℓ a (stateAt M0 tr j).k.M t ∧
      (stateAt M0 tr (j + 1)).k.M = applyPath (stateAt M0 tr j).k.M t ∧
      Commit ℓ M0 (stateAt M0 tr j).k a t (stateAt M0 tr (j + 1)).k ∧
      (t.length = lw.length ∧ ∀ (m : Nat) (sl : LocalStep E C), lw[m]? = some sl →
        ∃ t0, t[m]? = some t0 ∧ Realizes a sl t0) ∧
      (∃ x n, CanonicalNames x n 1 lw) ∧
      ValidE ℓ M0 (stateAt M0 tr j).k ∧ ValidE ℓ M0 (stateAt M0 tr (j + 1)).k := by
  obtain ⟨st, w, x, n, r, hj, hl, _, -⟩ := hcom
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  obtain ⟨_, _, a, _, t, _, hR, ha, hrp, hP, hcom⟩ := cemStep_commit_realization hstep hne
  have hc : CanonicalNames x n 1 lw := hcan st (List.mem_of_getElem? hj) w x n lw hl _ hR
  rw [← hpre, ← hpost]
  have hcom' := hcom
  obtain ⟨_, ⟨_, hw, hM⟩, _, _, _⟩ := hcom
  refine ⟨a, t, ha, hw, hM, hcom', rpath_realizes hrp hc hP, ⟨x, n, hc⟩, ?_, ?_⟩
  · rw [hpre]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 j))
  · rw [hpost]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 (j + 1)))

/-- A local execution none of whose steps moves `r` has a realization none of whose steps
    moves it. -/
theorem no_globalStepMoves {a : U} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
    (h : t.length = lw.length ∧ ∀ (m : Nat) (sl : LocalStep E C), lw[m]? = some sl →
      ∃ t0, t[m]? = some t0 ∧ Realizes a sl t0)
    {r : Endpoint E} (hn : ∀ sl ∈ lw, ¬ Moves r sl) : ∀ t0 ∈ t, ¬ GlobalStepMoves r t0 := by
  intro t0 ht0 hm
  obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
  obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back h hmm
  exact hn sl (List.mem_of_getElem? hsl) (realizes_moves hrz hm)

/-- Environment statements environment delivery (`EnvironmentDeliveryCorrectness`). -/
theorem environment_delivery_correctness (ℓ : C → C → Prop) (M0 : RawState4 U E C)
    (π : Protocol E Msg) : EnvironmentDeliveryCorrectness (W := W) ℓ M0 π := by
  intro tr creA creR creB j Λ lw g r d hrun hcan hcom hdel hund hR hB
  obtain ⟨-, hm⟩ := hdel
  have hne : lw ≠ [] := by
    intro h0
    subst h0
    cases r with
    | some r0 => obtain ⟨i, _, _, _, hi, _⟩ := hm; simp at hi
    | none => obtain ⟨i, _, _, hi, _⟩ := hm; simp at hi
  obtain ⟨a, t, ha, hw, hM, hcm, hreal, -, hV, hV'⟩ := coreRun_commit_realization hrun hcan hcom hne
  clear hcom
  obtain ⟨cB, hBid, hBown⟩ := hB
  have hdd : ∀ t0 ∈ t, ¬ GlobalStepMoves d.dual t0 := no_globalStepMoves hreal (fun sl h => (hund sl h).1)
  -- every move of `d` is a transfer over `g`
  have hmd : ∀ t0 ∈ t, GlobalStepMoves d t0 → ∃ c', t0 = .transfer d g c' := by
    intro t0 ht0 hmv
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal hmm
    have hx := (hund sl (List.mem_of_getElem? hsl)).2.2.1 (realizes_moves hrz hmv)
    subst hx
    exact hrz
  -- `d` with the owner of `ḡ`, once it is there
  have hBd : ∀ (M' : RawState4 U E C) (t' : List (GlobalStep U E C)), ExecutionPath ℓ a M' t' →
      (∀ t0 ∈ t', t0 ∈ t) → ownerOf M' d = some cB → ownerOf M' g.dual = some cB →
      (∀ t0 ∈ t, ¬ GlobalStepMoves g.dual t0) → ownerOf (applyPath M' t') d = some cB :=
    fun M' t' hw' hsub hd hg hng =>
      ownerOf_track_path hw' hd hg (fun t0 h => hng t0 (hsub t0 h)) (fun t0 h => hmd t0 (hsub t0 h))
  cases r with
  | some r0 =>
    obtain ⟨i, j', f, σ, hi, hdf, hj'⟩ := hm
    obtain ⟨cR, hRid, hRown⟩ := hR
    have hrr : ∀ t0 ∈ t, ¬ GlobalStepMoves r0.dual t0 :=
      no_globalStepMoves hreal (fun sl h => (hund sl h).2.2.2 r0 rfl)
    obtain ⟨t0, ht0, c0, hc0⟩ := hreal.2 _ _ hi
    rw [hc0] at ht0
    obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
    have hpref : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take i)) r0.dual = some cR :=
      ownerOf_keep_path hpre1 hRown (fun t1 h => hrr t1 (List.mem_of_mem_take h))
    obtain ⟨_, _, hpeer, hfL⟩ := duplicate_legal_owners hleg
    rw [hpref] at hpeer
    cases hpeer
    have h1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.duplicate a cR r0 f σ))
        d.dual = some cR := by
      rw [hdf]
      show ownerOf _ ⟨f, σ.flip⟩ = some cR
      rw [ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, newOwner_flip]
    have hdend : ownerOf (stateAt M0 tr (j + 1)).k.M d.dual = some cR := by
      rw [hM, hsplit]
      exact ownerOf_keep_path hrest h1 (fun t1 h => hdd t1 (List.mem_of_mem_drop h))
    have hrend : ownerOf (stateAt M0 tr (j + 1)).k.M r0.dual = some cR := by
      rw [hM]; exact ownerOf_keep_path hw hRown hrr
    obtain ⟨-, hRid'⟩ := commit_owner_keep hV hV' ha hcm hRid (fun _ => hrend) hRown
    refine ⟨⟨cR, hRid', hdend⟩, fun hgn => ?_⟩
    have hng := no_globalStepMoves hreal hgn
    obtain ⟨t2, ht2, c2, hc2⟩ := hreal.2 _ _ hj'
    rw [hc2] at ht2
    obtain ⟨hpre2, hleg2, hrest2, hsplit2⟩ := path_split hw ht2
    have hgpref : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take j')) g.dual = some cB :=
      ownerOf_keep_path hpre2 hBown (fun t1 h => hng t1 (List.mem_of_mem_take h))
    obtain ⟨hdL, hpeer2⟩ := transfer_legal_target hleg2
    rw [hgpref] at hpeer2
    cases hpeer2
    have hd1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take j')) (.transfer d g cB)) d =
        some cB := by
      rw [ownerOf_apply_transfer hdL, if_pos rfl]
    have hg1 := ownerOf_keep_step hleg2 hgpref (hng _ (List.mem_of_getElem? ht2))
    have hBend : ownerOf (stateAt M0 tr (j + 1)).k.M d = some cB := by
      rw [hM, hsplit2]
      exact hBd _ _ hrest2 (fun t1 h => List.mem_of_mem_drop h) hd1 hg1 hng
    have hgend : ownerOf (stateAt M0 tr (j + 1)).k.M g.dual = some cB := by
      rw [hM]; exact ownerOf_keep_path hw hBown hng
    obtain ⟨-, hBid'⟩ := commit_owner_keep hV hV' ha hcm hBid (fun _ => hgend) hBown
    exact ⟨cB, hBid', hBend⟩
  | none =>
    obtain ⟨i, f, σ, hi, hdf⟩ := hm
    have hRA : creR = creA := hR
    subst hRA
    obtain ⟨t0, ht0, c0, hc0⟩ := hreal.2 _ _ hi
    rw [hc0] at ht0
    obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
    obtain ⟨_, _, hpeer, hfL⟩ := duplicate_legal_owners hleg
    have h1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.duplicate a c0 g f σ))
        d.dual = some a := by
      rw [hdf]
      show ownerOf _ ⟨f, σ.flip.flip⟩ = some a
      rw [Sign.flip_flip, ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, CEM.newOwner_self]
    have hdend : ownerOf (stateAt M0 tr (j + 1)).k.M d.dual = some a := by
      rw [hM, hsplit]
      exact ownerOf_keep_path hrest h1 (fun t1 h => hdd t1 (List.mem_of_mem_drop h))
    have hadom : a ∈ (stateAt M0 tr j).k.M.2.dom := (hV.2.2.2.2.1 a).1 (by rw [ha]; rfl)
    have hadom' : a ∈ (applyPath (stateAt M0 tr j).k.M t).2.dom := by
      rw [← hM]; exact owner_mem_dom hV'.1 hdend
    have hcom2 : Commit ℓ M0 (stateAt M0 tr j).k a t (stateAt M0 tr (j + 1)).k := hcm
    obtain ⟨_, ⟨_, _, _⟩, _, hJ, _⟩ := hcom2
    refine ⟨⟨a, by rw [identities_commit hJ, path_identities_executor hw hadom hadom', ha], hdend⟩, fun hgn => ?_⟩
    have hng := no_globalStepMoves hreal hgn
    have hgpref : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take i)) g.dual = some cB :=
      ownerOf_keep_path hpre1 hBown (fun t1 h => hng t1 (List.mem_of_mem_take h))
    rw [hgpref] at hpeer
    cases hpeer
    have hd1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.duplicate a cB g f σ)) d =
        some cB := by
      rw [hdf, ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, newOwner_flip]
    have hg1 := ownerOf_keep_step hleg hgpref (hng _ (List.mem_of_getElem? ht0))
    have hBend : ownerOf (stateAt M0 tr (j + 1)).k.M d = some cB := by
      rw [hM, hsplit]
      exact hBd _ _ hrest (fun t1 h => List.mem_of_mem_drop h) hd1 hg1 hng
    have hgend : ownerOf (stateAt M0 tr (j + 1)).k.M g.dual = some cB := by
      rw [hM]; exact ownerOf_keep_path hw hBown hng
    obtain ⟨-, hBid'⟩ := commit_owner_keep hV hV' ha hcm hBid
      (fun _ => hgend) hBown
    exact ⟨cB, hBid', hBend⟩

end Delivery

end Entelia.Core
