/-
  Entelia-SEL — Proofs: D4.2 Session Ready, the run-level composition
  (`reports/2026-12-08-sel-revision-5-draft.md` D4.2, D17.12)

  The Session Provider's finishing commit (`session_initialization`: the dup across `e⁺ = a`,
  the transfers of `f⁺` and `e⁺` over `g` and of `g` to the requester, nothing else moved,
  the endpoints distinct) placed in a CEM run:
  * `handover_at`: a commit transferring `p` over `g`, moving `p` only over `g` and never moving
    `ḡ`, leaves `p` with the owner of `ḡ` (Rule 5.6). Core's X4.1 argument, for any endpoint and
    without X4.1's ban on moving `g` itself (the Session Provider hands `g` on in the same commit).
  * `dup_peer_at`: a dup across `r` gives the new peer end `f⁻` to the owner of `r̄` (Rule 5.5),
    kept to the end of the commit when nothing moves `r̄` or `f⁻`.
  * `session_handover`: right after the finishing commit, `R` (the owner of `e⁻`, the registry
    spawned for the session) owns `f⁻`, and `U` (the owner of `ḡ`, the User executor) owns `f⁺`
    and the admin end `e⁺`.
  * `session_ready`: at a later index `j`, if `U` has accepted `Endpoint(f⁺)` (Core's E3, as the
    User executor witness does: `accepts_environment`) and the three ends are kept (retention),
    then `parent_j(U) = R` through `f⁺` (D3.1) and `U` owns `e⁺`.
  * `principal_constant`: on a history linked from creation data with I4's `PrincipalStable`,
    every commit carries the creation principal. The User Provider's configured policy gives
    that principal (`userRequest(u, e⁺)`, a composition hypothesis discharged in L4).

  The far-end facts (`R` owns `e⁻`, `U` owns `ḡ`, `R ≠ U`), the acceptance and the retention
  are explicit hypotheses, as the review allows. Relinquishment is only for the three
  endpoints of `session_initialization`, on the provider's view.
-/

import Entelia.SEL.Proofs.ResolutionAccounting
import Entelia.SEL.Witness.SessionInitialization
import Entelia.SEL.Proofs.AdminAuthorityProvenance

namespace Entelia.SEL

open Entelia.Foundation Entelia.Execution Entelia.Distributed Entelia.CEM Entelia.Core

set_option linter.unusedSectionVars false

section Run

variable {W X U E0 Msg : Type} [DecidableEq U] [DecidableEq E0] [DecidableEq X] [DecidableEq Msg]

local notation "E" => ChannelName E0 X
local notation "C" => MessageMultiset Msg

variable {ℓ : MessageMultiset Msg → MessageMultiset Msg → Prop} {M0 : RawState4 U (ChannelName E0 X) (MessageMultiset Msg)}
variable {tr : List (TraceStep W X U (ChannelName E0 X) (MessageMultiset Msg))}

/-- Ownership is functional: two executors owning one endpoint are the same. -/
theorem ownerIs_unique {s : DEMState W X U E C} {cre cre' : ExecutorIdentity U} {p : Endpoint E}
    (h : OwnerIs M0 s cre p) (h' : OwnerIs M0 s cre' p) : cre = cre' := by
  obtain ⟨b, hb, ho⟩ := h
  obtain ⟨b', hb', ho'⟩ := h'
  rw [ho] at ho'
  injection ho' with ho'
  subst ho'
  rw [hb] at hb'
  injection hb'

/-- **Handover by a transfer** (Rule 5.6, one commit): a commit of `A` transferring `p` over `g`,
    moving `p` only over `g` and never moving `ḡ`, leaves `p` with the owner of `ḡ`. -/
theorem handover_at (hrun : RunHypotheses ℓ M0 tr) {creA : ExecutorIdentity U} (hcan : CanonicalNamesFor creA tr)
    {j : Nat} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hcom : CommitsAt tr j creA Λ lw)
    {i : Nat} {p g : Endpoint E} (hi : lw[i]? = some (.transfer p g)) (hng : ∀ sl ∈ lw, ¬ Moves g.dual sl)
    (hmp : ∀ sl ∈ lw, Moves p sl → sl = .transfer p g) {creB : ExecutorIdentity U}
    (hB : OwnerIs M0 (stateAt M0 tr j) creB g.dual) : OwnerIs M0 (stateAt M0 tr (j + 1)) creB p := by
  have hne : lw ≠ [] := fun h => by rw [h] at hi; simp at hi
  obtain ⟨a, t, ha, hw, hM, hcm, hreal, -, hV, hV'⟩ := coreRun_commit_realization hrun hcan hcom hne
  obtain ⟨cB, hBid, hBown⟩ := hB
  have hng' := no_globalStepMoves hreal hng
  have hmd : ∀ t0 ∈ t, GlobalStepMoves p t0 → ∃ c', t0 = .transfer p g c' := by
    intro t0 ht0 hmv
    obtain ⟨mm, hmm⟩ := List.mem_iff_getElem?.1 ht0
    obtain ⟨sl, hsl, hrz⟩ := rpath_realizes_back hreal hmm
    have hx := hmp sl (List.mem_of_getElem? hsl) (realizes_moves hrz hmv)
    subst hx
    exact hrz
  obtain ⟨t2, ht2, c2, hc2⟩ := hreal.2 _ _ hi
  rw [hc2] at ht2
  obtain ⟨hpre2, hleg2, hrest2, hsplit2⟩ := path_split hw ht2
  have hgpref : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take i)) g.dual = some cB :=
    ownerOf_keep_path hpre2 hBown (fun t1 h => hng' t1 (List.mem_of_mem_take h))
  obtain ⟨hdL, hpeer2⟩ := transfer_legal_target hleg2
  rw [hgpref] at hpeer2
  cases hpeer2
  have hd1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.transfer p g cB)) p = some cB := by
    rw [ownerOf_apply_transfer hdL, if_pos rfl]
  have hg1 := ownerOf_keep_step hleg2 hgpref (hng' _ (List.mem_of_getElem? ht2))
  have hBend : ownerOf (stateAt M0 tr (j + 1)).k.M p = some cB := by
    rw [hM, hsplit2]
    exact ownerOf_track_path hrest2 hd1 hg1 (fun t1 h => hng' t1 (List.mem_of_mem_drop h))
      (fun t1 h => hmd t1 (List.mem_of_mem_drop h))
  have hgend : ownerOf (stateAt M0 tr (j + 1)).k.M g.dual = some cB := by
    rw [hM]; exact ownerOf_keep_path hw hBown hng'
  obtain ⟨-, hBid'⟩ := commit_owner_keep hV hV' ha hcm hBid (fun _ => hgend) hBown
  exact ⟨cB, hBid', hBend⟩

/-- **The peer end of a dup** (Rule 5.5, one commit): a dup across `r` gives the new end
    `⟨f, σ.flip⟩` to the owner of `r̄`, which keeps it to the end of the commit when nothing
    moves `r̄` or that end. -/
theorem dup_peer_at (hrun : RunHypotheses ℓ M0 tr) {creA : ExecutorIdentity U} (hcan : CanonicalNamesFor creA tr)
    {j : Nat} {Λ : LocalView E C} {lw : List (LocalStep E C)} (hcom : CommitsAt tr j creA Λ lw)
    {i : Nat} {r : Endpoint E} {f : E} {σ : Sign} (hi : lw[i]? = some (.duplicate r f σ))
    (hnr : ∀ sl ∈ lw, ¬ Moves r.dual sl) (hnf : ∀ sl ∈ lw, ¬ Moves ⟨f, σ.flip⟩ sl) {creR : ExecutorIdentity U}
    (hR : OwnerIs M0 (stateAt M0 tr j) creR r.dual) : OwnerIs M0 (stateAt M0 tr (j + 1)) creR ⟨f, σ.flip⟩ := by
  have hne : lw ≠ [] := fun h => by rw [h] at hi; simp at hi
  obtain ⟨a, t, ha, hw, hM, hcm, hreal, -, hV, hV'⟩ := coreRun_commit_realization hrun hcan hcom hne
  obtain ⟨cR, hRid, hRown⟩ := hR
  have hrr := no_globalStepMoves hreal hnr
  have hff := no_globalStepMoves hreal hnf
  obtain ⟨t0, ht0, c0, hc0⟩ := hreal.2 _ _ hi
  rw [hc0] at ht0
  obtain ⟨hpre1, hleg, hrest, hsplit⟩ := path_split hw ht0
  have hpref : ownerOf (applyPath (stateAt M0 tr j).k.M (t.take i)) r.dual = some cR :=
    ownerOf_keep_path hpre1 hRown (fun t1 h => hrr t1 (List.mem_of_mem_take h))
  obtain ⟨_, _, hpeer, hfL⟩ := duplicate_legal_owners hleg
  rw [hpref] at hpeer
  cases hpeer
  have h1 : ownerOf (apply (applyPath (stateAt M0 tr j).k.M (t.take i)) (.duplicate a cR r f σ))
      ⟨f, σ.flip⟩ = some cR := by
    rw [ownerOf_apply_duplicate, if_neg hfL, if_pos rfl, newOwner_flip]
  have hdend : ownerOf (stateAt M0 tr (j + 1)).k.M ⟨f, σ.flip⟩ = some cR := by
    rw [hM, hsplit]
    exact ownerOf_keep_path hrest h1 (fun t1 h => hff t1 (List.mem_of_mem_drop h))
  have hrend : ownerOf (stateAt M0 tr (j + 1)).k.M r.dual = some cR := by
    rw [hM]; exact ownerOf_keep_path hw hRown hrr
  obtain ⟨-, hRid'⟩ := commit_owner_keep hV hV' ha hcm hRid (fun _ => hrend) hRown
  exact ⟨cR, hRid', hdend⟩

/-- **Session handover (D4.2 steps 3–5 in the run)**: right after the Session Provider's
    finishing commit at `j`, the owner `R` of `e⁻ = ā` owns `f⁻`, and the owner `U` of `ḡ` owns
    `f⁺` and `e⁺ = a`. The commit facts are `session_initialization`'s. -/
theorem session_handover (hrun : RunHypotheses ℓ M0 tr) {creP : ExecutorIdentity U}
    (hcan : CanonicalNamesFor creP tr) {j : Nat} {Λ : LocalView E C} {lw : List (LocalStep E C)}
    (hcom : CommitsAt tr j creP Λ lw) {a g ρ : Endpoint E} {f : E} {τ' : Sign}
    (hdup : LocalStep.duplicate a f τ' ∈ lw) (hxf : LocalStep.transfer ⟨f, τ'⟩ g ∈ lw)
    (hxa : LocalStep.transfer a g ∈ lw)
    (htr : ∀ sl ∈ lw, ∀ p q, sl = LocalStep.transfer p q → (p = ⟨f, τ'⟩ ∧ q = g) ∨ (p = a ∧ q = g) ∨ (p = g ∧ q = ρ))
    (hcl : ∀ sl ∈ lw, ∀ e, sl ≠ LocalStep.close e)
    (hdist : (⟨f, τ'⟩ : Endpoint E) ≠ a.dual ∧ a ≠ a.dual ∧ g ≠ a.dual ∧
      (⟨f, τ'⟩ : Endpoint E) ≠ g.dual ∧ a ≠ g.dual ∧ g ≠ g.dual ∧
      (⟨f, τ'⟩ : Endpoint E) ≠ ⟨f, τ'.flip⟩ ∧ a ≠ ⟨f, τ'.flip⟩ ∧ g ≠ ⟨f, τ'.flip⟩ ∧
      a ≠ ⟨f, τ'⟩ ∧ g ≠ ⟨f, τ'⟩)
    {creR creU : ExecutorIdentity U} (hR : OwnerIs M0 (stateAt M0 tr j) creR a.dual)
    (hU : OwnerIs M0 (stateAt M0 tr j) creU g.dual) (hRU : creR ≠ creU) :
    OwnerIs M0 (stateAt M0 tr (j + 1)) creR ⟨f, τ'.flip⟩ ∧ OwnerIs M0 (stateAt M0 tr (j + 1)) creU ⟨f, τ'⟩ ∧
      OwnerIs M0 (stateAt M0 tr (j + 1)) creU a := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hdist
  have hag : a ≠ g := fun e => hRU (ownerIs_unique hR (e ▸ hU))
  -- every move is one of the three transfers
  have mv : ∀ sl ∈ lw, ∀ x, Moves x sl →
      (x = ⟨f, τ'⟩ ∧ sl = .transfer ⟨f, τ'⟩ g) ∨ (x = a ∧ sl = .transfer a g) ∨ (x = g ∧ sl = .transfer g ρ) := by
    intro sl hsl x hm
    cases sl with
    | transfer p q =>
      change p = x at hm
      subst hm
      rcases htr _ hsl p q rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl⟩)
    | close e => exact absurd rfl (hcl _ hsl e)
    | _ => exact hm.elim
  have nm : ∀ x, x ≠ ⟨f, τ'⟩ → x ≠ a → x ≠ g → ∀ sl ∈ lw, ¬ Moves x sl := by
    intro x h1 h2 h3 sl hsl hm
    rcases mv sl hsl x hm with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact h1 e
    · exact h2 e
    · exact h3 e
  have hnad := nm a.dual (Ne.symm d1) (Ne.symm d2) (Ne.symm d3)
  have hngd := nm g.dual (Ne.symm d4) (Ne.symm d5) (Ne.symm d6)
  have hnfm := nm ⟨f, τ'.flip⟩ (Ne.symm d7) (Ne.symm d8) (Ne.symm d9)
  have hmf : ∀ sl ∈ lw, Moves ⟨f, τ'⟩ sl → sl = .transfer ⟨f, τ'⟩ g := by
    intro sl hsl hm
    rcases mv sl hsl _ hm with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e.symm d10
    · exact absurd e.symm d11
  have hma : ∀ sl ∈ lw, Moves a sl → sl = .transfer a g := by
    intro sl hsl hm
    rcases mv sl hsl _ hm with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e d10
    · exact e
    · exact absurd e hag
  obtain ⟨i1, hi1⟩ := List.mem_iff_getElem?.1 hdup
  obtain ⟨i2, hi2⟩ := List.mem_iff_getElem?.1 hxf
  obtain ⟨i3, hi3⟩ := List.mem_iff_getElem?.1 hxa
  exact ⟨dup_peer_at hrun hcan hcom hi1 hnad hnfm hR, handover_at hrun hcan hcom hi2 hngd hmf hU,
    handover_at hrun hcan hcom hi3 hngd hma hU⟩

/-- Retention from `j₁` to `j₂`: held at `j₁` and kept across each step up to `j₂`. -/
theorem holdsDuring_of_kept {cre : ExecutorIdentity U} {p : Endpoint E} {j₁ j₂ : Nat}
    (h₁ : OwnerIs M0 (stateAt M0 tr j₁) cre p)
    (hk : ∀ j', j₁ ≤ j' → j' < j₂ → OwnerIs M0 (stateAt M0 tr j') cre p → OwnerIs M0 (stateAt M0 tr (j' + 1)) cre p) :
    HoldsDuring M0 tr cre p j₁ j₂ := by
  intro j hj1 hj2
  induction j with
  | zero => have : j₁ = 0 := by omega
            subst this; exact h₁
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj1 with e | hlt
    · rw [← e]; exact h₁
    · exact hk j (by omega) (by omega) (ih (by omega) (by omega))

/-- **Session Ready (D4.2)**: with the finishing commit at `j₀` as in `session_handover`, if `R`
    keeps `f⁻` and `U` keeps `f⁺` and `e⁺` from `j₀ + 1` to `j` (retention, C6.2), and `U`'s
    RegistryRef at `j` is `Endpoint(f⁺)` (its E3 acceptance), then `parent_j(U) = R` through `f⁺`
    and `U` owns the admin end `e⁺` at `j`. -/
theorem session_ready (hrun : RunHypotheses ℓ M0 tr) {creP : ExecutorIdentity U}
    (hcan : CanonicalNamesFor creP tr) {j₀ : Nat} {Λ : LocalView E C} {lw : List (LocalStep E C)}
    (hcom : CommitsAt tr j₀ creP Λ lw) {a g ρ : Endpoint E} {f : E} {τ' : Sign}
    (hdup : LocalStep.duplicate a f τ' ∈ lw) (hxf : LocalStep.transfer ⟨f, τ'⟩ g ∈ lw)
    (hxa : LocalStep.transfer a g ∈ lw)
    (htr : ∀ sl ∈ lw, ∀ p q, sl = LocalStep.transfer p q → (p = ⟨f, τ'⟩ ∧ q = g) ∨ (p = a ∧ q = g) ∨ (p = g ∧ q = ρ))
    (hcl : ∀ sl ∈ lw, ∀ e, sl ≠ LocalStep.close e)
    (hdist : (⟨f, τ'⟩ : Endpoint E) ≠ a.dual ∧ a ≠ a.dual ∧ g ≠ a.dual ∧
      (⟨f, τ'⟩ : Endpoint E) ≠ g.dual ∧ a ≠ g.dual ∧ g ≠ g.dual ∧
      (⟨f, τ'⟩ : Endpoint E) ≠ ⟨f, τ'.flip⟩ ∧ a ≠ ⟨f, τ'.flip⟩ ∧ g ≠ ⟨f, τ'.flip⟩ ∧
      a ≠ ⟨f, τ'⟩ ∧ g ≠ ⟨f, τ'⟩)
    {creR creU : ExecutorIdentity U} (hR : OwnerIs M0 (stateAt M0 tr j₀) creR a.dual)
    (hU : OwnerIs M0 (stateAt M0 tr j₀) creU g.dual) (hRU : creR ≠ creU)
    {ρE : EnvironmentInterpretation E C} {j : Nat} (hj : j₀ < j)
    (hkR : ∀ j', j₀ + 1 ≤ j' → j' < j → OwnerIs M0 (stateAt M0 tr j') creR ⟨f, τ'.flip⟩ →
      OwnerIs M0 (stateAt M0 tr (j' + 1)) creR ⟨f, τ'.flip⟩)
    (hkU : ∀ j', j₀ + 1 ≤ j' → j' < j → OwnerIs M0 (stateAt M0 tr j') creU ⟨f, τ'⟩ →
      OwnerIs M0 (stateAt M0 tr (j' + 1)) creU ⟨f, τ'⟩)
    (hkA : ∀ j', j₀ + 1 ≤ j' → j' < j → OwnerIs M0 (stateAt M0 tr j') creU a →
      OwnerIs M0 (stateAt M0 tr (j' + 1)) creU a)
    (href : RegistryRefAt M0 ρE tr j creU (.endpoint ⟨f, τ'⟩)) :
    ParentAt M0 ρE tr j creU creR ⟨f, τ'⟩ ∧ OwnerIs M0 (stateAt M0 tr j) creU a := by
  obtain ⟨h1, h2, h3⟩ := session_handover hrun hcan hcom hdup hxf hxa htr hcl hdist hR hU hRU
  have kR := holdsDuring_of_kept h1 hkR
  have kU := holdsDuring_of_kept h2 hkU
  have kA := holdsDuring_of_kept h3 hkA
  exact ⟨⟨href, kU j (by omega) (Nat.le_refl _), kR j (by omega) (Nat.le_refl _)⟩, kA j (by omega) (Nat.le_refl _)⟩

end Run

/-! ## The principal along a history -/

section History

variable {E Msg : Type} [DecidableEq E] [DecidableEq Msg]

local notation "C" => MessageMultiset Msg

/-- **I4 along a history**: on a history linked from creation data `v` with `PrincipalStable`,
    every commit's view and final data carry the principal of `v`. -/
theorem principal_constant {Pr : Type} (principal : C → Pr) {v : C} {h : List (CommittedExecution E C)}
    (hl : Linked (some v) h)
    (hS : ∀ cm ∈ h, ∀ Λ', commitFinalView cm = some Λ' → principal Λ'.data = principal cm.view.data) :
    ∀ (k : Nat), ∀ cm, h[k]? = some cm → principal cm.view.data = principal v ∧
      ∀ Λ', commitFinalView cm = some Λ' → principal Λ'.data = principal v := by
  intro k
  induction k with
  | zero =>
    intro cm hk
    rcases linked_view_data hl hk with ⟨-, hd⟩ | ⟨_, _, _, h0, _⟩
    · rw [hd]
      exact ⟨rfl, fun Λ' hf => by rw [hS cm (mem_of_getElem?_some hk) Λ' hf, hd]⟩
    · cases h0
  | succ k ih =>
    intro cm hk
    rcases linked_view_data hl hk with ⟨h0, -⟩ | ⟨k0, c, Λ, hk0, hc, hfc, hd⟩
    · cases h0
    injection hk0 with hk0; subst hk0
    have hv : principal cm.view.data = principal v := by rw [← hd]; exact (ih c hc).2 Λ hfc
    exact ⟨hv, fun Λ' hf => by rw [hS cm (mem_of_getElem?_some hk) Λ' hf, hv]⟩

end History

end Entelia.SEL
