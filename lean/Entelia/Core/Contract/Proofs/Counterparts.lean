/-
  Entelia-Core — Proofs: the counterparts of a provisioned child (`spec/core.md`: the provider contract,
  counterparts and handover)

  Only the provider acts in its commit. An endpoint keeps its owner through every step of the
  realization that does not move it (transfer it or close its channel); a dup across `k`
  gives the far new end to the owner of `k̄` at that step, and a transfer over `ρ` gives the
  moved end to the owner of `ρ̄` at that step. The steps of `S` move only endpoints allocated
  in the commit (the access ends and `g`), which canonical names keep apart from `q` and from
  each other, and liveness keeps apart from the endpoints `k̄` and `ρ̄` that exist before the
  commit and are never closed in it.
-/

import Entelia.Core.Contract.Statements
import Entelia.Core.Contract.Proofs.ChildHeld
import Entelia.Core.Contract.Proofs.Trace
import Entelia.Core.Bootstrap.Proofs.RootRun

namespace Entelia.Core

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Specialized

set_option linter.unusedSectionVars false

/-! ## Owners along an execution path -/

section Path

variable {U E0 X C : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [CommMonoid C]
  {ℓ : C → C → Prop}

local notation "E" => ChannelName E0 X

/-- A step of the realization moves endpoint `r`: transfers it, or closes its channel. -/
def GlobalStepMoves (r : Endpoint E) : GlobalStep U E C → Prop
  | .transfer p _ _ => p = r
  | .close e => e = r.channel
  | _ => False

theorem ownerOf_keep_step {M : RawState4 U E C} {t0 : GlobalStep U E C} {r : Endpoint E} {c : U}
    (hl : LegalStep ℓ M t0) (h : ownerOf M r = some c) (hm : ¬ GlobalStepMoves r t0) :
    ownerOf (apply M t0) r = some c := by
  obtain ⟨hL, _⟩ := ownerOf_eq_some.1 h
  cases t0 with
  | compute a d => rw [ownerOf_apply_compute]; exact h
  | write p d v => rw [Provider.ownerOf_write]; exact h
  | read p u v => rw [ownerOf_apply_read]; exact h
  | terminate a => rw [Provider.ownerOf_rede]; exact h
  | spawn a b v e σ => rw [ownerOf_apply_spawn, if_pos hL]; exact h
  | duplicate a b q f σ => rw [ownerOf_apply_duplicate, if_pos hL]; exact h
  | transfer p q b =>
    rw [ownerOf_apply_transfer (transfer_legal_target hl).1, if_neg (fun h' => hm h'.symm)]; exact h
  | close e => rw [Provider.ownerOf_redc, if_neg (fun h' => hm h'.symm)]; exact h

/-- An endpoint keeps its owner along a path that never moves it. -/
theorem ownerOf_keep_path {a : U} {r : Endpoint E} {c : U} {t : List (GlobalStep U E C)} :
    ∀ {M : RawState4 U E C}, ExecutionPath ℓ a M t →
      ownerOf M r = some c → (∀ t0 ∈ t, ¬ GlobalStepMoves r t0) → ownerOf (applyPath M t) r = some c := by
  induction t with
  | nil => intro M _ h _; exact h
  | cons t0 w ih =>
    intro M hp h hm
    obtain ⟨hl, _, hw⟩ := hp
    exact ih hw (ownerOf_keep_step hl h (hm t0 List.mem_cons_self))
      (fun t1 ht1 => hm t1 (List.mem_cons_of_mem _ ht1))

/-- An endpoint stays live along a path that never closes its channel. -/
theorem live_path {a : U} {r : Endpoint E} {t : List (GlobalStep U E C)} :
    ∀ {M : RawState4 U E C}, ExecutionPath ℓ a M t →
      (∃ c, ownerOf M r = some c) → (∀ t0 ∈ t, t0 ≠ .close r.channel) →
      ∃ c, ownerOf (applyPath M t) r = some c := by
  induction t with
  | nil => intro M _ h _; exact h
  | cons t0 w ih =>
    intro M hp hc0 hm
    obtain ⟨hl, _, hw⟩ := hp
    obtain ⟨c, hc⟩ := hc0
    refine ih hw ?_ (fun t1 ht1 => hm t1 (List.mem_cons_of_mem _ ht1))
    cases t0 with
    | transfer p q b =>
      by_cases hx : p = r
      · subst hx
        exact ⟨b, by rw [ownerOf_apply_transfer (transfer_legal_target hl).1, if_pos rfl]⟩
      · exact ⟨c, ownerOf_keep_step hl hc hx⟩
    | close e =>
      by_cases hx : e = r.channel
      · subst hx
        exact absurd rfl (hm _ List.mem_cons_self)
      · exact ⟨c, ownerOf_keep_step hl hc hx⟩
    | compute => exact ⟨c, ownerOf_keep_step hl hc id⟩
    | write => exact ⟨c, ownerOf_keep_step hl hc id⟩
    | read => exact ⟨c, ownerOf_keep_step hl hc id⟩
    | spawn => exact ⟨c, ownerOf_keep_step hl hc id⟩
    | duplicate => exact ⟨c, ownerOf_keep_step hl hc id⟩
    | terminate => exact ⟨c, ownerOf_keep_step hl hc id⟩

/-- A path split at a step. -/
theorem path_split {a : U} {M : RawState4 U E C} {t : List (GlobalStep U E C)} {m : Nat}
    {t0 : GlobalStep U E C} (hw : ExecutionPath ℓ a M t) (ht : t[m]? = some t0) :
    ExecutionPath ℓ a M (t.take m) ∧ LegalStep ℓ (applyPath M (t.take m)) t0 ∧
      ExecutionPath ℓ a (apply (applyPath M (t.take m)) t0) (t.drop (m + 1)) ∧
      applyPath M t = applyPath (apply (applyPath M (t.take m)) t0) (t.drop (m + 1)) := by
  have hlt : m < t.length := by
    rcases Nat.lt_or_ge m t.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at ht
  have hd : t.drop m = t0 :: t.drop (m + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    congr
    exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ht)
  have ht' : t = t.take m ++ t0 :: t.drop (m + 1) := by
    rw [← hd, List.take_append_drop]
  have hw' := hw
  rw [ht'] at hw'
  obtain ⟨h1, ⟨h2, _, h3⟩⟩ := execPath_append hw'
  refine ⟨h1, h2, h3, ?_⟩
  rw [show applyPath M t = applyPath M (t.take m ++ t0 :: t.drop (m + 1)) from congrArg _ ht',
    applyPath_append]
  rfl

theorem mem_drop_index {t : List (GlobalStep U E C)} {m : Nat} {t0 : GlobalStep U E C}
    (h : t0 ∈ t.drop m) : ∃ m', m ≤ m' ∧ t[m']? = some t0 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_drop] at hk
  exact ⟨m + k, Nat.le_add_right _ _, hk⟩

theorem mem_take_index {t : List (GlobalStep U E C)} {m : Nat} {t0 : GlobalStep U E C}
    (h : t0 ∈ t.take m) : ∃ m', m' < m ∧ t[m']? = some t0 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
  have hkm : k < m := by
    rcases Nat.lt_or_ge k m with h1 | h1
    · exact h1
    · rw [List.getElem?_take, if_neg (by omega)] at hk; cases hk
  rw [List.getElem?_take, if_pos hkm] at hk
  exact ⟨k, hkm, hk⟩

/-- A name a step allocates is not the channel of an endpoint that is live before the path
    and never closed along it. -/
theorem alloc_ne_live {a : U} {M : RawState4 U E C} {t : List (GlobalStep U E C)} {r : Endpoint E}
    (hw : ExecutionPath ℓ a M t) (h : ∃ c, ownerOf M r = some c) (hm : ∀ t0 ∈ t, t0 ≠ .close r.channel)
    {mm : Nat} {a' c' : U} {q' : Endpoint E} {f : E} {σ : Sign}
    (ht : t[mm]? = some (.duplicate a' c' q' f σ)) : f ≠ r.channel := by
  intro hf
  obtain ⟨h1, h2, -, -⟩ := path_split hw ht
  obtain ⟨c, hc⟩ := live_path h1 h (fun t0 ht0 => hm t0 (List.mem_of_mem_take ht0))
  obtain ⟨hL, _⟩ := ownerOf_eq_some.1 hc
  obtain ⟨_, _, _, hfL⟩ := h2
  exact hfL (hf ▸ hL)

end Path


/-! ## Local steps and their realization under canonical names -/

section Realization

variable {U E0 X Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- The realized step of a local step of `a`, with the identity renaming. -/
def Realizes (a : U) : LocalStep E C → GlobalStep U E C → Prop
  | .compute d, t0 => t0 = .compute a d
  | .write p d v, t0 => t0 = .write p d v
  | .read p _ v, t0 => ∃ u', t0 = .read p.dual u' v
  | .spawn v e σ, t0 => ∃ c, t0 = .spawn a c v e σ
  | .duplicate q f σ, t0 => ∃ c, t0 = .duplicate a c q f σ
  | .transfer p q, t0 => ∃ c, t0 = .transfer p q c
  | .close e, t0 => t0 = .close e
  | .terminate, t0 => t0 = .terminate a

theorem rpath_head {a : U} {x : X} {n k : Nat} {α : Endpoint E → C} {s : LocalStep E C}
    {lw : List (LocalStep E C)} {t0 : GlobalStep U E C} {w : List (GlobalStep U E C)} {ρn : E → E}
    (hr : RealizationWalk a id α (s :: lw) (t0 :: w) ρn) (hc : ∀ e, localAllocatedName s = some e → e = .allocated x n k)
    (hp : ∀ e, allocatedName t0 = some e → e = .allocated x n k) :
    Realizes a s t0 ∧ ∃ α', RealizationWalk a id α' lw w ρn := by
  cases s with
  | compute d => exact ⟨hr.1, _, hr.2⟩
  | write p d v =>
    obtain ⟨ht, hr'⟩ := hr
    exact ⟨show t0 = _ by rw [ht, renameEndpoint_id], _, hr'⟩
  | read p u v =>
    obtain ⟨ht, hr'⟩ := hr
    exact ⟨⟨u + α p, show t0 = _ by rw [ht, renameEndpoint_id]⟩, _, hr'⟩
  | spawn v e σ =>
    obtain ⟨c, e', ht, hr'⟩ := hr
    have h1 := hc e rfl
    have h2 := hp e' (by rw [ht]; rfl)
    have hee : e' = e := by rw [h1, h2]
    rw [hee] at ht hr'
    rw [setAt_id_self] at hr'
    exact ⟨⟨c, ht⟩, _, hr'⟩
  | duplicate q f σ =>
    obtain ⟨c, f', ht, hr'⟩ := hr
    have h1 := hc f rfl
    have h2 := hp f' (by rw [ht]; rfl)
    have hff : f' = f := by rw [h1, h2]
    rw [hff, renameEndpoint_id] at ht
    rw [hff, setAt_id_self] at hr'
    exact ⟨⟨c, ht⟩, _, hr'⟩
  | transfer p q =>
    obtain ⟨c, ht, hr'⟩ := hr
    exact ⟨⟨c, show t0 = _ by rw [ht, renameEndpoint_id, renameEndpoint_id]⟩, _, hr'⟩
  | close e =>
    obtain ⟨ht, hr'⟩ := hr
    exact ⟨ht, _, hr'⟩
  | terminate => exact ⟨hr.1, _, hr.2⟩

/-- Under canonical names the realization has the local steps' shape, index by index. -/
theorem rpath_realizes {a : U} {x : X} {n : Nat} :
    ∀ {k : Nat} {α : Endpoint E → C} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)} {ρn : E → E},
      RealizationWalk a id α lw t ρn → CanonicalNames x n k lw → PrescribedNames x n k t →
      t.length = lw.length ∧ ∀ (m : Nat) (sl : LocalStep E C), lw[m]? = some sl →
        ∃ t0, t[m]? = some t0 ∧ Realizes a sl t0
  | _, _, [], [], _, _, _, _ => ⟨rfl, fun m sl h => by simp at h⟩
  | _, _, [], _ :: _, _, hr, _, _ => absurd hr id
  | _, _, s :: _, [], _, hr, _, _ => by cases s <;> simp [RealizationWalk] at hr
  | _, _, _ :: _, t0 :: _, _, hr, ⟨hc0, hc⟩, ⟨hp0, hp⟩ => by
    obtain ⟨hh, _, hr'⟩ := rpath_head hr hc0 hp0
    obtain ⟨hlen, hall⟩ := rpath_realizes hr' hc hp
    refine ⟨by simp [hlen], fun m sl h => ?_⟩
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨t0, rfl, hh⟩
    | succ m => simpa using hall m sl (by simpa using h)

/-- The local step at the index of a realized step. -/
theorem rpath_realizes_back {a : U} {lw : List (LocalStep E C)} {t : List (GlobalStep U E C)}
    (h : t.length = lw.length ∧ ∀ (m : Nat) (sl : LocalStep E C), lw[m]? = some sl →
        ∃ t0, t[m]? = some t0 ∧ Realizes a sl t0)
    {m : Nat} {t0 : GlobalStep U E C} (ht : t[m]? = some t0) :
    ∃ sl, lw[m]? = some sl ∧ Realizes a sl t0 := by
  have hlt : m < lw.length := by
    rw [← h.1]
    rcases Nat.lt_or_ge m t.length with h1 | h1
    · exact h1
    · simp [List.getElem?_eq_none h1] at ht
  obtain ⟨t1, ht1, hr⟩ := h.2 m lw[m] (List.getElem?_eq_getElem hlt)
  rw [ht] at ht1
  cases ht1
  exact ⟨_, List.getElem?_eq_getElem hlt, hr⟩

/-- The name a local step at index `m` allocates under canonical names. -/
theorem canonical_allocName_at {x : X} {n : Nat} :
    ∀ {k : Nat} {lw : List (LocalStep E C)} {m : Nat} {sl : LocalStep E C} {e : E},
      CanonicalNames x n k lw → lw[m]? = some sl → localAllocatedName sl = some e → e = .allocated x n (k + m)
  | _, [], _, _, _, _, h, _ => by simp at h
  | _, _ :: _, 0, _, e, ⟨h0, _⟩, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using h0 e he
  | _, _ :: _, m + 1, _, _, ⟨_, h1⟩, h, he => by
    rw [canonical_allocName_at h1 (by simpa using h) he]
    congr 1
    omega

/-- A realized step that moves `r` comes from a local step that moves it. -/
theorem realizes_moves {a : U} {sl : LocalStep E C} {t0 : GlobalStep U E C} {r : Endpoint E}
    (h : Realizes a sl t0) (hm : GlobalStepMoves r t0) : Moves r sl := by
  cases sl with
  | transfer p q =>
    obtain ⟨c, ht⟩ := h
    subst ht
    exact hm
  | close e =>
    change t0 = _ at h
    subst h
    exact hm
  | compute d => change t0 = _ at h; subst h; exact hm
  | write p d v => change t0 = _ at h; subst h; exact hm
  | read p u v => obtain ⟨_, ht⟩ := h; subst ht; exact hm
  | spawn v e σ => obtain ⟨_, ht⟩ := h; subst ht; exact hm
  | duplicate q f σ => obtain ⟨_, ht⟩ := h; subst ht; exact hm
  | terminate => change t0 = _ at h; subst h; exact hm

end Realization


/-! ## Counterparts and handover -/

section Counterparts

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

/-- A non-empty Concrete Execution Model commit, with its realization and its Atomic Execution Model commit.
-/
theorem cemStep_commit_realization {ℓ : C → C → Prop} {M0 : RawState4 U E C} {s s' : DEMState W X U E C}
    {cre : ExecutorIdentity U} {w : W} {x : X} {n : Nat} {lw : List (LocalStep E C)}
    (h : CEMStep ℓ M0 s (.commit cre w x n lw) s') (hne : lw ≠ []) :
    ∃ obs Λ a α t ρ, s.right cre = some ⟨w, x, n, Λ, obs⟩ ∧ (identities M0 s.k.J).executor a = some cre ∧
      RealizationWalk a id α lw t ρ ∧ PrescribedNames x n 1 t ∧ Commit ℓ M0 s.k a t s'.k := by
  cases h with
  | other h hl => exact absurd (hl _ _ _ _ _ rfl) hne
  | @commit _ _ _ _ obs Λ _ a ρ t _ k' _ hR hid _ hreal hcom _ hP =>
    exact ⟨obs, Λ, a, _, t, ρ, hR, hid, hreal.1, hP, hcom⟩

/-- The handover steps of a provisioning effect with a handover. -/
theorem handover_steps {env : EnvironmentClause E C} {P : Provider.Role E Msg} {m : Msg}
    {ρ : Option (Endpoint E)} {N : List (Endpoint E)} {Λ : LocalView E C} {lw : List (LocalStep E C)} {S : List Nat}
    {i : Nat} {q : Endpoint E} {v : C} {acc : List (Provider.AccessGrant E)}
    {hand : Option (Provider.Handover E)} {hd : Provider.Handover E}
    (h : Provider.ProvisioningEffect env P m ρ N Λ lw S i q v acc hand) (hh : hand = some hd) :
    ∃ cb, ρ = some cb ∧ lw[hd.dupIndex]? = some (LocalStep.duplicate q hd.f hd.σ) ∧
      lw[hd.transferIndex]? = some (LocalStep.transfer hd.requesterEnd cb) ∧ N = [hd.requesterEnd] := by
  obtain ⟨-, -, -, hm, -⟩ := h
  subst hh
  cases ρ with
  | none => exact hm.elim
  | some cb => exact ⟨cb, rfl, hm⟩

theorem allocated_index_inj {x : X} {n m1 m2 : Nat}
    (h : (ChannelName.allocated x n (1 + m1) : E) = ChannelName.allocated x n (1 + m2)) : m1 = m2 := by
  simp only [ChannelName.allocated.injEq, true_and] at h
  omega

/-- The provider contract, counterparts and handover (`ChildCounterparts`). -/
theorem child_counterparts (ℓ : C → C → Prop) (M0 : RawState4 U E C) (env : EnvironmentClause E C)
    (P : Provider.Role E Msg) : ChildCounterparts (W := W) ℓ M0 env P := by
  intro tr creP j Λ lw m ρ Ns S i q v acc hand hrun hcan hcom heff hno
  dsimp only
  obtain ⟨st, w, x, n, r, hj, hl, _, -⟩ := hcom
  obtain ⟨hpre, hpost, hstep⟩ := coreRun_at hrun.1 hj
  rw [hl] at hstep
  rw [← hpre, ← hpost]
  have hi := heff.1
  have hne : lw ≠ [] := fun h0 => by simp [h0] at hi
  obtain ⟨_, _, a, _, t, _, hR, ha, hrp, hP, hcom⟩ := cemStep_commit_realization hstep hne
  have hc : CanonicalNames x n 1 lw := hcan st (List.mem_of_getElem? hj) w x n lw hl _ hR
  have hreal := rpath_realizes hrp hc hP
  obtain ⟨_, ⟨_, hw, hM⟩, _, hJ, _⟩ := hcom
  have hV : ValidE ℓ M0 st.pre.k := by
    rw [hpre]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 j))
  have hV' : ValidE ℓ M0 st.post.k := by
    rw [hpost]
    exact reachable_valid (ℓ := ℓ) (M0 := M0) hrun.2.1 _
      (projects_to_em_reachable (W := W) (X := X) (ℓ := ℓ) (M0 := M0) _ (coreRun_reachable_distributed hrun.1 (j + 1)))
  have hacc := heff.2.2.1
  -- the steps of `S` move only the access ends and `g`
  have hclass : ∀ (rr : Endpoint E) (mm : Nat) (t0 : GlobalStep U E C), t[mm]? = some t0 → GlobalStepMoves rr t0 →
      (mm ∉ S ∧ ∃ sl, lw[mm]? = some sl ∧ Moves rr sl) ∨
      (∃ a' ∈ acc, rr = a'.childEnd ∧ ∃ q' c', t0 = .transfer rr q' c') ∨
      (∃ hd, hand = some hd ∧ rr = hd.requesterEnd ∧ ∃ q' c', t0 = .transfer rr q' c') := by
    intro rr mm t0 ht hm
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal ht
    have hmv := realizes_moves hrz hm
    by_cases hS : mm ∈ S
    · rcases (heff.2.2.2.2.2.1 mm).1 hS with h0 | ⟨a', ha', h0 | h0⟩ | ⟨hd, hh, h0 | h0⟩
      · subst h0; rw [hi] at hsl; cases hsl; simp [Moves] at hmv
      · subst h0; rw [(hacc a' ha').1] at hsl; cases hsl; simp [Moves] at hmv
      · subst h0; rw [(hacc a' ha').2] at hsl; cases hsl
        obtain ⟨c', hc'⟩ := hrz
        simp only [Moves] at hmv
        exact .inr (.inl ⟨a', ha', hmv.symm, q, c', by rw [hc', hmv]⟩)
      · obtain ⟨cb, -, h1, -, -⟩ := handover_steps heff hh
        subst h0; rw [h1] at hsl; cases hsl; simp [Moves] at hmv
      · obtain ⟨cb, -, -, h2, -⟩ := handover_steps heff hh
        subst h0; rw [h2] at hsl; cases hsl
        obtain ⟨c', hc'⟩ := hrz
        simp only [Moves] at hmv
        exact .inr (.inr ⟨hd, hh, hmv.symm, cb, c', by rw [hc', hmv]⟩)
    · exact .inl ⟨hS, sl, hsl, hmv⟩
  -- for the endpoints of the no-later-move condition
  have hmoves : ∀ rr, (∀ mm sl, lw[mm]? = some sl → mm ∉ S → ¬ Moves rr sl) →
      ∀ (mm : Nat) (t0 : GlobalStep U E C), t[mm]? = some t0 → GlobalStepMoves rr t0 →
      (∃ a' ∈ acc, rr = a'.childEnd ∧ ∃ q' c', t0 = .transfer rr q' c') ∨
      (∃ hd, hand = some hd ∧ rr = hd.requesterEnd ∧ ∃ q' c', t0 = .transfer rr q' c') := by
    intro rr hrr mm t0 ht hm
    rcases hclass rr mm t0 ht hm with ⟨hS, sl, hsl, hmv⟩ | h | h
    · exact absurd hmv (hrr mm sl hsl hS)
    · exact .inl h
    · exact .inr h
  have hnoclose : ∀ rr, (∀ mm sl, lw[mm]? = some sl → mm ∉ S → ¬ Moves rr sl) →
      ∀ t0 ∈ t, t0 ≠ .close rr.channel := by
    intro rr hrr t0 ht0 heq
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
    rcases hmoves rr hrr mm t0 hmm (by rw [heq]; exact rfl) with
      ⟨_, _, _, _, _, hx⟩ | ⟨_, _, _, _, _, hx⟩ <;> (rw [heq] at hx; cases hx)
  have hdupt : ∀ a' ∈ acc, ∃ c', t[a'.dupIndex]? = some (.duplicate a c' a'.k a'.f a'.σ) := by
    intro a' ha'
    obtain ⟨t0, ht0, c', hc'⟩ := hreal.2 _ _ (hacc a' ha').1
    exact ⟨c', hc' ▸ ht0⟩
  -- an endpoint live before the commit is none of the endpoints `S` moves
  have hlive : ∀ rr, (∀ mm sl, lw[mm]? = some sl → mm ∉ S → ¬ Moves rr sl) →
      ∀ c, ownerOf st.pre.k.M rr = some c → ∀ t0 ∈ t, ¬ GlobalStepMoves rr t0 := by
    intro rr hrr c hc0 t0 ht0 hm
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
    rcases hmoves rr hrr mm t0 hmm hm with ⟨a', ha', hre, -⟩ | ⟨hd, hh, hre, -⟩
    · obtain ⟨c', hd'⟩ := hdupt a' ha'
      exact alloc_ne_live hw ⟨c, hc0⟩ (hnoclose rr hrr) hd' (by rw [hre]; rfl)
    · obtain ⟨cb, -, h1, -, -⟩ := handover_steps heff hh
      obtain ⟨t1, ht1, c', hc'⟩ := hreal.2 _ _ h1
      rw [hc'] at ht1
      exact alloc_ne_live hw ⟨c, hc0⟩ (hnoclose rr hrr) ht1 (by rw [hre]; rfl)
  have hrs := fun (rr : Endpoint E) hrr (mm : Nat) (sl : LocalStep E C) hsl hS =>
    hno mm sl hsl hS rr hrr
  have hqn : q.channel = ChannelName.allocated x n (1 + i) := canonical_allocName_at hc hi rfl
  have hfn : ∀ a' ∈ acc, a'.f = ChannelName.allocated x n (1 + a'.dupIndex) :=
    fun a' ha' => canonical_allocName_at hc (hacc a' ha').1 rfl
  have hgn : ∀ hd, hand = some hd → hd.f = ChannelName.allocated x n (1 + hd.dupIndex) := by
    intro hd hh
    obtain ⟨cb, -, h1, -, -⟩ := handover_steps heff hh
    exact canonical_allocName_at hc h1 rfl
  have hadom : a ∈ st.pre.k.M.2.dom := (hV.2.2.2.2.1 a).1 (by rw [ha]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · -- `q`: the provider's, from the spawn on
    obtain ⟨t0, ht0, b, hb⟩ := hreal.2 _ _ hi
    rw [hb] at ht0
    obtain ⟨_, hleg, hrest, hsplit⟩ := path_split hw ht0
    obtain ⟨_, _, _, hqL⟩ := hleg
    have h1 : ownerOf (apply (applyPath st.pre.k.M (t.take i)) (.spawn a b v q.channel q.sign)) q =
        some a := by
      rw [ownerOf_apply_spawn, if_neg hqL, if_pos rfl, CEM.newOwner_self]
    have hqrs := hrs q (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    have hend : ownerOf st.post.k.M q = some a := by
      rw [hM, hsplit]
      refine ownerOf_keep_path hrest h1 (fun t1 ht1 hm => ?_)
      obtain ⟨mm, -, hmm⟩ := mem_drop_index ht1
      rcases hmoves q hqrs mm t1 hmm hm with ⟨a', ha', hre, -⟩ | ⟨hd, hh, hre, -⟩
      · have he : i = a'.dupIndex := allocated_index_inj (hqn.symm.trans ((congrArg Endpoint.channel hre).trans (hfn a' ha')))
        have h2 := (hacc a' ha').1
        rw [← he, hi] at h2
        cases h2
      · have he : i = hd.dupIndex :=
          allocated_index_inj (hqn.symm.trans ((congrArg Endpoint.channel hre).trans (hgn hd hh)))
        obtain ⟨cb, -, h2, -, -⟩ := handover_steps heff hh
        rw [← he, hi] at h2
        cases h2
    have hadom' : a ∈ (applyPath st.pre.k.M t).2.dom := by
      rw [← hM]; exact owner_mem_dom hV'.1 hend
    refine ⟨a, ?_, hend⟩
    rw [identities_commit hJ, path_identities_executor hw hadom hadom', ha]
  · -- the access ends: the far end goes to the owner of `k̄` at the dup
    intro a' ha' cre ⟨c, hcid, hcown⟩
    have hkrs := hrs a'.k.dual
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨a', ha', rfl⟩)))
    have hkeep := hlive a'.k.dual hkrs c hcown
    obtain ⟨c', hd'⟩ := hdupt a' ha'
    obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw hd'
    have hpref : ownerOf (applyPath st.pre.k.M (t.take a'.dupIndex)) a'.k.dual = some c :=
      ownerOf_keep_path hpre1 hcown (fun t0 h => hkeep t0 (List.mem_of_mem_take h))
    obtain ⟨_, _, hpeer, hfL⟩ := duplicate_legal_owners hleg
    rw [hpref] at hpeer
    cases hpeer
    have h1 : ownerOf (apply (applyPath st.pre.k.M (t.take a'.dupIndex)) (.duplicate a c a'.k a'.f a'.σ))
        a'.childEnd.dual = some c := by
      show ownerOf _ ⟨a'.f, a'.σ.flip⟩ = some c
      rw [ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, newOwner_flip]
    have hcrs := hrs a'.childEnd.dual (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨a', ha', rfl⟩)))))
    have hend : ownerOf st.post.k.M a'.childEnd.dual = some c := by
      rw [hM, hsplit]
      refine ownerOf_keep_path hrest h1 (fun t1 ht1 hm => ?_)
      obtain ⟨mm, -, hmm⟩ := mem_drop_index ht1
      rcases hmoves _ hcrs mm t1 hmm hm with ⟨a'', ha'', hre, -⟩ | ⟨hd, hh, hre, -⟩
      · have he : a'.dupIndex = a''.dupIndex := allocated_index_inj
          ((hfn a' ha').symm.trans ((congrArg Endpoint.channel hre).trans (hfn a'' ha'')))
        have h2 := (hacc a'' ha'').1
        rw [← he, (hacc a' ha').1] at h2
        simp only [Option.some.injEq, LocalStep.duplicate.injEq] at h2
        have hs : a'.σ.flip = a''.σ := congrArg Endpoint.sign hre
        rw [← h2.2.2] at hs
        exact Sign.flip_ne_self _ hs
      · have he : a'.dupIndex = hd.dupIndex := allocated_index_inj
          ((hfn a' ha').symm.trans ((congrArg Endpoint.channel hre).trans (hgn hd hh)))
        obtain ⟨cb, -, h2, -, -⟩ := handover_steps heff hh
        rw [← he, (hacc a' ha').1] at h2
        simp only [Option.some.injEq, LocalStep.duplicate.injEq] at h2
        have hs : a'.σ.flip = hd.σ := congrArg Endpoint.sign hre
        rw [← h2.2.2] at hs
        exact Sign.flip_ne_self _ hs
    have hkend : ownerOf st.post.k.M a'.k.dual = some c := by
      rw [hM]; exact ownerOf_keep_path hw hcown hkeep
    obtain ⟨-, hid'⟩ := commit_owner_keep hV hV' ha ⟨_, ⟨‹_›, hw, hM⟩, ‹_›, hJ, ‹_›⟩ hcid
      (fun _ => hkend) hcown
    exact ⟨c, hid', hend⟩
  · -- `h`: `g` goes to the owner of `ρ̄` at its transfer and stays if nothing moves it later
    intro hd cb hh hρ hnm cre ⟨c, hcid, hcown⟩
    obtain ⟨cb', hρ', -, h2, -⟩ := handover_steps heff hh
    rw [hρ] at hρ'
    cases hρ'
    subst hρ
    have hbrs := hrs cb.dual (List.mem_append_right _ (List.mem_singleton_self _))
    have hkeep := hlive cb.dual hbrs c hcown
    obtain ⟨t0, ht0, c', hc'⟩ := hreal.2 _ _ h2
    rw [hc'] at ht0
    obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
    have hpref : ownerOf (applyPath st.pre.k.M (t.take hd.transferIndex)) cb.dual = some c :=
      ownerOf_keep_path hpre1 hcown (fun t0 h => hkeep t0 (List.mem_of_mem_take h))
    obtain ⟨hgL, hpeer⟩ := transfer_legal_target hleg
    rw [hpref] at hpeer
    cases hpeer
    have h1 : ownerOf (apply (applyPath st.pre.k.M (t.take hd.transferIndex)) (.transfer hd.requesterEnd cb c))
        hd.requesterEnd = some c := by
      rw [ownerOf_apply_transfer hgL, if_pos rfl]
    have hend : ownerOf st.post.k.M hd.requesterEnd = some c := by
      rw [hM, hsplit]
      refine ownerOf_keep_path hrest h1 (fun t1 ht1 hm => ?_)
      obtain ⟨mm, hmm1, hmm⟩ := mem_drop_index ht1
      obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal hmm
      exact hnm mm sl (by omega) hsl _ List.mem_cons_self (realizes_moves hrz hm)
    have hbend : ownerOf st.post.k.M cb.dual = some c := by
      rw [hM]; exact ownerOf_keep_path hw hcown hkeep
    obtain ⟨-, hid'⟩ := commit_owner_keep hV hV' ha ⟨_, ⟨‹_›, hw, hM⟩, ‹_›, hJ, ‹_›⟩ hcid
      (fun _ => hbend) hcown
    exact ⟨c, hid', hend⟩

end Counterparts

end Entelia.Core
