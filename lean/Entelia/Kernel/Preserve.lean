/-
  Entelia Kernel — preservation (K-C3)
  Source: `spec/kernel.md` K1.7, K7.2, K8.1, K8.2 (K-C3).

  `Valid_K` is preserved by commit and restore, and a commit has the frame of K1.7.
  - A commit: from its effect (`Effect.lean`), clause by clause. The clauses other than the
    generation bound do not mention the generation (`ValidCore`).
  - A restore: every journal prefix of a valid state is valid, by induction along its legal
    history from a valid genesis.
-/

import Entelia.Kernel.Effect

namespace Entelia.Kernel

open Entelia.Foundation

set_option linter.unusedSectionVars false

variable {U E C Sid Auth Name : Type} [DecidableEq U] [DecidableEq E] [CommMonoid C]

local notation "KSt" => KState U E C Sid Auth Name
local notation "KM" => KernelModel U E C Sid Auth Name
local notation "Res" => Result E Sid Auth Name C
local notation "Env" => Envelope Sid Auth C
local notation "Step" => TStep U E C
local notation "Rec" => Record U E Sid Auth Name C

/-! ## Validity without the generation bound -/

/-- `Valid_K` without the bound `η_j ≤ η`: no clause here mentions the generation. -/
def ValidCore (K : KM) (k : KSt) : Prop :=
  Valid4 k.M ∧ EnvelopesOK K k ∧ CreationOK K k ∧ (LegalHistory K k.J ∧ replay K k.J = k.M) ∧
  RootOK K k ∧ ControlLinksOK K k ∧ RegistryOK K k ∧ AuthorityOK K k ∧ OutcomesOK k ∧
  ChannelsOK K k

theorem valid_iff {K : KM} {k : KSt} :
    Valid K k ↔ ValidCore K k ∧ ∀ rec ∈ k.J, rec.gen ≤ k.gen := by
  constructor
  · rintro ⟨h1, h2, h3, ⟨h4, h4', h4''⟩, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨h1, h2, h3, ⟨h4, h4'⟩, h5, h6, h7, h8, h9, h10⟩, h4''⟩
  · rintro ⟨⟨h1, h2, h3, ⟨h4, h4'⟩, h5, h6, h7, h8, h9, h10⟩, h4''⟩
    exact ⟨h1, h2, h3, ⟨h4, h4', h4''⟩, h5, h6, h7, h8, h9, h10⟩

/-! ## Journal append -/

section Journal

theorem getElem?_append_of {α : Type} {J l : List α} {i : Nat} {x : α} (h : J[i]? = some x) :
    (J ++ l)[i]? = some x := by
  rcases Nat.lt_or_ge i J.length with hi | hi
  · rw [List.getElem?_append_left hi]; exact h
  · rw [List.getElem?_eq_none_iff.mpr hi] at h; cases h

theorem lt_of_getElem? {α : Type} {J : List α} {i : Nat} {x : α} (h : J[i]? = some x) :
    i < J.length := by
  rcases Nat.lt_or_ge i J.length with hi | hi
  · exact hi
  · rw [List.getElem?_eq_none_iff.mpr hi] at h; cases h

theorem getElem?_snoc {α : Type} {J : List α} {x y : α} {i : Nat} (h : (J ++ [y])[i]? = some x) :
    (i < J.length ∧ J[i]? = some x) ∨ (i = J.length ∧ x = y) := by
  rcases Nat.lt_or_ge i J.length with hi | hi
  · exact Or.inl ⟨hi, by rwa [List.getElem?_append_left hi] at h⟩
  · right
    rw [List.getElem?_append_right hi] at h
    cases hk : i - J.length with
    | zero =>
      rw [hk] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hk) hi, h.symm⟩
    | succ n =>
      rw [hk] at h
      simp at h

theorem getElem?_snoc_last {α : Type} (J : List α) (y : α) : (J ++ [y])[J.length]? = some y := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem requestInfo_mono {J : List Rec} {rec : Rec} {rq : EventRef} {info : ReqInfo Sid Name C} (h : RequestInfo J rq info) :
    RequestInfo (J ++ [rec]) rq info := by
  obtain ⟨i, r, hi, h1, h2⟩ := h
  exact ⟨i, r, getElem?_append_of hi, h1, h2⟩

theorem issued_mono {J : List Rec} {rec : Rec} {g : EventRef} {subj : Subject Sid} {α : Auth} (h : Issued J g subj α) :
    Issued (J ++ [rec]) g subj α := by
  obtain ⟨i, r, hi, h1, h2⟩ := h
  exact ⟨i, r, getElem?_append_of hi, h1, h2⟩

theorem attributed_mono {J : List Rec} {rec : Rec} {g : EventRef} {c : CreRef} (h : Attributed J g c) :
    Attributed (J ++ [rec]) g c := by
  obtain ⟨i, r, rq, b0, hi, h1, h2⟩ := h
  exact ⟨i, r, rq, b0, getElem?_append_of hi, h1, h2⟩

theorem registered_mono {J : List Rec} {rec : Rec} {reg : EventRef} {n : Name} {c : CreRef} (h : Registered J reg n c) :
    Registered (J ++ [rec]) reg n c := by
  obtain ⟨i, r, hi, h1, h2⟩ := h
  refine ⟨i, r, getElem?_append_of hi, h1, ?_⟩
  rcases h2 with ⟨rq, info, h3, h4, h5⟩ | ⟨rq, g, b0, info, s', v0, svc, h3, h4, h5, h6⟩
  · exact Or.inl ⟨rq, info, h3, requestInfo_mono h4, h5⟩
  · exact Or.inr ⟨rq, g, b0, info, s', v0, svc, h3, requestInfo_mono h4, h5, h6⟩

theorem attributed_append {J : List Rec} {rec : Rec} {g : EventRef} {c : CreRef} (h : Attributed (J ++ [rec]) g c) :
    Attributed J g c ∨
      (∃ rq b0, rec.r.kind = .prov rq g b0 ∧ c = .event ⟨rec.gen, J.length + 1, .creation⟩) := by
  obtain ⟨i, r, rq, b0, hi, h1, h2⟩ := h
  rcases getElem?_snoc hi with ⟨-, hi'⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨i, r, rq, b0, hi', h1, h2⟩
  · exact Or.inr ⟨rq, b0, h1, h2⟩

theorem chanAlloc_append {J : List Rec} {rec : Rec} {r : EventRef} {e : E} (h : ChanAlloc (J ++ [rec]) r e) :
    (ChanAlloc J r e ∧ TStep.redc e ∉ rec.w) ∨
      (r = ⟨rec.gen, J.length + 1, r.tag⟩ ∧ (r.tag, e) ∈ rec.γ.chans) := by
  obtain ⟨i, r', hi, h1, h2, h3⟩ := h
  rcases getElem?_snoc hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨⟨i, r', hi', h1, h2, fun j rec' hij hj => h3 j rec' hij
      (getElem?_append_of hj)⟩, h3 J.length rec hlt (getElem?_snoc_last J rec)⟩
  · exact Or.inr ⟨h1, h2⟩

theorem chanAlloc_keep {J : List Rec} {rec : Rec} {r : EventRef} {e : E} (h : ChanAlloc J r e) (hw : TStep.redc e ∉ rec.w) :
    ChanAlloc (J ++ [rec]) r e := by
  obtain ⟨i, r', hi, h1, h2, h3⟩ := h
  refine ⟨i, r', getElem?_append_of hi, h1, h2, fun j rec' hij hj => ?_⟩
  rcases getElem?_snoc hj with ⟨-, hj'⟩ | ⟨-, rfl⟩
  · exact h3 j rec' hij hj'
  · exact hw

theorem chanAlloc_new {J : List Rec} {rec : Rec} {τ : Tag} {e : E} (h : (τ, e) ∈ rec.γ.chans) :
    ChanAlloc (J ++ [rec]) ⟨rec.gen, J.length + 1, τ⟩ e := by
  refine ⟨J.length, rec, getElem?_snoc_last J rec, rfl, h, fun j rec' hij hj => ?_⟩
  rcases getElem?_snoc hj with ⟨hlt, -⟩ | ⟨rfl, -⟩
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_of_lt hij))
  · exact absurd hij (Nat.lt_irrefl _)

theorem replay_snoc (K : KM) (J : List Rec) (rec : Rec) :
    replay K (J ++ [rec]) = applyPath (replay K J) rec.w := by
  unfold replay; rw [List.foldl_append]; rfl

end Journal

/-! ## Envelopes after a commit -/

/-- The new executor of a provision. -/
def ChildCase (K : KM) (k : KSt) (r : Res) (w : List Step) (x : U) (e : Env) : Prop :=
  ∃ (rq g : EventRef) (b0 : C) (e1 : E) (σ : Sign) (ρc : U), r.kind = .prov rq g b0 ∧
    x ∉ k.M.2.dom ∧ (∀ z, z ∈ (applyPath k.M w).2.dom → z ∉ k.M.2.dom → z = x) ∧
    e.cre = .event (k.nextRef .creation) ∧ (K.spec e.s).B e.b ∧ ¬ (K.spec e.s).roles .root ∧
    Issued k.J g (.request rq e.s) e.α ∧ (Tag.control, e1) ∈ allocChans r.kind w ∧
    Owns (applyPath k.M w) x ⟨e1, σ⟩ ∧ Owns (applyPath k.M w) ρc ⟨e1, σ.flip⟩ ∧
    Live K k.M .rho ρc

section Envelopes

theorem envAt_inj {K : KM} (hc : ModelContracts K) {M : RawState4 U E C} {x : U} {e e' : Env}
    (h : EnvAt K M x e) (h' : EnvAt K M x e') : e = e' :=
  hc (Option.some.inj (h.symm.trans h'))

theorem old_B {K : KM} {k : KSt} (hc : ModelContracts K) (hv : ValidCore K k) {x : U} {e : Env}
    (h : EnvAt K k.M x e) : (K.spec e.s).B e.b := by
  obtain ⟨d₁, h₁, hB⟩ := hv.2.1 x (FinMap.mem_dom_iff_exists.mpr ⟨_, h⟩)
  rw [envAt_inj hc h₁ h] at hB; exact hB

/-- Every envelope after a commit is an old one with new data (same specification, authority
    and creation reference, data in `B`), or the child of a provision. -/
theorem decode {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hc : ModelContracts K) (hv : ValidCore K k) (hgen : GenAdm K k r a d)
    (gam : GammaEff K k r a d w) {x : U} {e : Env} (h : EnvAt K (applyPath k.M w) x e) :
    (∃ e₀, EnvAt K k.M x e₀ ∧ e₀.s = e.s ∧ e₀.α = e.α ∧ e₀.cre = e.cre ∧ (K.spec e.s).B e.b ∧
      (r.kind = .term → x ≠ a)) ∨ ChildCase K k r w x e := by
  have hEnv := hgen.1
  have hBr := hgen.2.2.2.2.2.2.1
  unfold EnvAt at h
  -- the initiator's new envelope
  have at_a : K.enc { d with b := r.b' } = K.enc e → r.kind ≠ .term →
      (∃ e₀, EnvAt K k.M a e₀ ∧ e₀.s = e.s ∧ e₀.α = e.α ∧ e₀.cre = e.cre ∧ (K.spec e.s).B e.b ∧
        (r.kind = .term → a ≠ a)) := by
    intro he ht
    have := hc he; subst this
    exact ⟨d, hEnv, rfl, rfl, rfl, hBr, fun h' => absurd h' ht⟩
  cases gam with
  | upd hk1 hk2 heq =>
    rw [heq] at h
    by_cases hx : x = a
    · subst hx; simp at h; exact Or.inl (at_a h hk2)
    · simp only [FinMap.lookup_insert, hx, ↓reduceIte] at h
      exact Or.inl ⟨e, h, rfl, rfl, rfl, old_B hc hv h, fun h' => absurd h' hk2⟩
  | @prov rq g b0 c dc e1 σ ρc hk heq hcM hca hdc hB hnr hiss hal hoc hoρ hρ =>
    have hkt : r.kind ≠ .term := fun h' => by rw [hk] at h'; cases h'
    rw [heq] at h
    by_cases hxc : x = c
    · subst hxc
      simp only [FinMap.lookup_insert, ↓reduceIte, Option.some.injEq] at h
      have := hc h; subst this
      refine Or.inr ⟨rq, g, b0, e1, σ, ρc, hk, hcM, ?_, hdc, hB, hnr, hiss, hal, hoc, hoρ, hρ⟩
      intro z hz hzM
      rw [heq] at hz
      by_cases hzx : z = x
      · exact hzx
      exfalso
      apply hzM
      obtain ⟨v, hv'⟩ := FinMap.mem_dom_iff_exists.mp hz
      by_cases hza : z = a
      · subst hza; exact FinMap.mem_dom_iff_exists.mpr ⟨_, hEnv⟩
      · simp only [FinMap.lookup_insert, hzx, hza, ↓reduceIte] at hv'
        exact FinMap.mem_dom_iff_exists.mpr ⟨v, hv'⟩
    · by_cases hx : x = a
      · subst hx; simp [hxc] at h; exact Or.inl (at_a h hkt)
      · simp only [FinMap.lookup_insert, hx, hxc, ↓reduceIte] at h
        exact Or.inl ⟨e, h, rfl, rfl, rfl, old_B hc hv h, fun h' => absurd h' hkt⟩
  | @term ρc dρ bρ hk heq hne hρ hρcre hB hreg =>
    rw [heq] at h
    by_cases hxa : x = a
    · subst hxa; simp at h
    · by_cases hxρ : x = ρc
      · subst hxρ
        simp only [FinMap.lookup_erase, hxa, ↓reduceIte, FinMap.lookup_insert,
          Option.some.injEq] at h
        have := hc h; subst this
        exact Or.inl ⟨dρ, hρ, rfl, rfl, rfl, hB, fun _ => hxa⟩
      · simp only [FinMap.lookup_erase, hxa, ↓reduceIte, FinMap.lookup_insert, hxρ] at h
        exact Or.inl ⟨e, h, rfl, rfl, rfl, old_B hc hv h, fun _ => hxa⟩

/-- Every live occurrence after a commit has an envelope. -/
theorem exists_env {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hv : ValidCore K k) (gam : GammaEff K k r a d w) {x : U}
    (hx : x ∈ (applyPath k.M w).2.dom) : ∃ e, EnvAt K (applyPath k.M w) x e := by
  obtain ⟨v, hxv⟩ := FinMap.mem_dom_iff_exists.mp hx
  have old : k.M.2.lookup x = some v → ∃ e, EnvAt K (applyPath k.M w) x e := fun h' => by
    obtain ⟨e, he, -⟩ := hv.2.1 x (FinMap.mem_dom_iff_exists.mpr ⟨v, h'⟩)
    exact ⟨e, by unfold EnvAt at he ⊢; rw [hxv, ← h', he]⟩
  cases gam with
  | upd _ _ heq =>
    by_cases hxa : x = a
    · subst hxa; exact ⟨{ d with b := r.b' }, by unfold EnvAt; rw [heq]; simp⟩
    · rw [heq] at hxv; simp only [FinMap.lookup_insert, hxa, ↓reduceIte] at hxv
      exact old hxv
  | @prov rq g b0 c dc _ _ _ _ heq =>
    by_cases hxc : x = c
    · subst hxc; exact ⟨dc, by unfold EnvAt; rw [heq]; simp⟩
    · by_cases hxa : x = a
      · subst hxa; exact ⟨{ d with b := r.b' }, by unfold EnvAt; rw [heq]; simp [hxc]⟩
      · rw [heq] at hxv; simp only [FinMap.lookup_insert, hxa, hxc, ↓reduceIte] at hxv
        exact old hxv
  | @term ρc dρ bρ _ heq =>
    by_cases hxa : x = a
    · rw [heq] at hxv; subst hxa; simp at hxv
    · by_cases hxρ : x = ρc
      · subst hxρ; exact ⟨{ dρ with b := bρ }, by unfold EnvAt; rw [heq]; simp [hxa]⟩
      · rw [heq] at hxv
        simp only [FinMap.lookup_erase, hxa, ↓reduceIte, FinMap.lookup_insert, hxρ] at hxv
        exact old hxv

/-- A live executor stays live with its creation reference, unless it terminates. -/
theorem live_keep {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hc : ModelContracts K) (hgen : GenAdm K k r a d) (gam : GammaEff K k r a d w)
    {cre : CreRef} {y : U} (h : Live K k.M cre y) (ht : r.kind = .term → cre ≠ r.cre) :
    Live K (applyPath k.M w) cre y := by
  obtain ⟨e, hy, hcre⟩ := h
  have hEnv := hgen.1
  unfold EnvAt at hy hEnv
  cases gam with
  | upd _ _ heq =>
    by_cases hya : y = a
    · subst hya
      have := envAt_inj hc hy hEnv; subst this
      exact ⟨{ e with b := r.b' }, by unfold EnvAt; rw [heq]; simp, hcre⟩
    · exact ⟨e, by unfold EnvAt; rw [heq]; simp [hya, hy], hcre⟩
  | @prov rq g b0 c dc _ _ _ _ heq hcM =>
    have hyc : y ≠ c := fun h' => hcM (h' ▸ FinMap.mem_dom_iff_exists.mpr ⟨_, hy⟩)
    by_cases hya : y = a
    · subst hya
      have := envAt_inj hc hy hEnv; subst this
      exact ⟨{ e with b := r.b' }, by unfold EnvAt; rw [heq]; simp [hyc], hcre⟩
    · exact ⟨e, by unfold EnvAt; rw [heq]; simp [hya, hyc, hy], hcre⟩
  | @term ρc dρ bρ hk heq hne hρ =>
    by_cases hya : y = a
    · subst hya
      have := envAt_inj hc hy hEnv; subst this
      exact absurd (hcre.symm.trans hgen.2.1) (ht hk)
    · by_cases hyρ : y = ρc
      · subst hyρ
        have := envAt_inj hc hy hρ; subst this
        exact ⟨{ e with b := bρ }, by unfold EnvAt; rw [heq]; simp [hya], hcre⟩
      · exact ⟨e, by unfold EnvAt; rw [heq]; simp [hya, hyρ, hy], hcre⟩

end Envelopes

/-! ## The clauses after a commit -/

/-- The state after committing `r` with witness `w` and data `γ` from `k`. -/
def after (k : KSt) (r : Res) (w : List Step) (γ : Gamma E Sid Name C) : KSt :=
  ⟨applyPath k.M w, k.J ++ [⟨k.gen, r, w, γ⟩], k.gen⟩

/-- What is known about one commit from a state satisfying `ValidCore`. -/
structure Ctx (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) (w : List Step)
    (γ : Gamma E Sid Name C) : Prop where
  hc : ModelContracts K
  hv : ValidCore K k
  gen : GenAdm K k r a d
  adm : AdmKind K k r a d
  leg : LegalPath K.ℓ k.M w
  rok : RecOK K k r d w γ
  gam : GammaEff K k r a d w
  tch : TouchOK K k r w
  alc : AllocOK k r w

section Clauses

theorem ValidCore.env {K : KM} {k : KSt} (h : ValidCore K k) : EnvelopesOK K k := h.2.1
theorem ValidCore.cre {K : KM} {k : KSt} (h : ValidCore K k) : CreationOK K k := h.2.2.1
theorem ValidCore.hist {K : KM} {k : KSt} (h : ValidCore K k) :
    LegalHistory K k.J ∧ replay K k.J = k.M := h.2.2.2.1
theorem ValidCore.root {K : KM} {k : KSt} (h : ValidCore K k) : RootOK K k := h.2.2.2.2.1
theorem ValidCore.ctl {K : KM} {k : KSt} (h : ValidCore K k) : ControlLinksOK K k :=
  h.2.2.2.2.2.1
theorem ValidCore.reg {K : KM} {k : KSt} (h : ValidCore K k) : RegistryOK K k :=
  h.2.2.2.2.2.2.1
theorem ValidCore.auth {K : KM} {k : KSt} (h : ValidCore K k) : AuthorityOK K k :=
  h.2.2.2.2.2.2.2.1
theorem ValidCore.out {K : KM} {k : KSt} (h : ValidCore K k) : OutcomesOK k :=
  h.2.2.2.2.2.2.2.2.1
theorem ValidCore.chan {K : KM} {k : KSt} (h : ValidCore K k) : ChannelsOK K k :=
  h.2.2.2.2.2.2.2.2.2

/-- A live creation reference is genesis or the `creation` reference of an event. -/
theorem origin_tag {K : KM} {k : KSt} (hv : ValidCore K k) {x : U} {e : Env}
    (h : EnvAt K k.M x e) :
    e.cre = .omega ∨ e.cre = .rho ∨ ∃ c : EventRef, e.cre = .event c ∧ c.tag = .creation := by
  rcases hv.cre.2 x e h with h1 | h1 | ⟨i, rec, rq, g, b0, _, _, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨_, h1, rfl⟩)

/-- A creation reference is recovered from its control reference. -/
theorem cre_of_ctl {cre : CreRef} {r : EventRef} (h : ctlRef cre = some r)
    (ho : cre = .omega ∨ cre = .rho ∨ ∃ c : EventRef, cre = .event c ∧ c.tag = .creation) :
    cre = .event { r with tag := .creation } := by
  rcases ho with rfl | rfl | ⟨c, rfl, ht⟩
  · cases h
  · cases h
  · simp only [ctlRef, Option.some.injEq] at h
    subst h
    obtain ⟨g, i, t⟩ := c
    simp only at ht
    subst ht
    rfl

/-- No live executor has the creation reference of the next commit. -/
theorem old_ne_next {K : KM} {k : KSt} (hv : ValidCore K k) {x : U} {e : Env}
    (h : EnvAt K k.M x e) : e.cre ≠ .event (k.nextRef .creation) := by
  intro he
  rcases hv.cre.2 x e h with h1 | h1 | ⟨i, rec, rq, g, b0, hi, _, h1⟩
  · rw [he] at h1; cases h1
  · rw [he] at h1; cases h1
  · rw [he] at h1
    simp only [KState.nextRef, CreRef.event.injEq, EventRef.mk.injEq] at h1
    have hlt := lt_of_getElem? hi
    rw [← Nat.add_right_cancel h1.2.1] at hlt
    exact Nat.lt_irrefl _ hlt

theorem touch_boundary {K : KM} {k : KSt} {r : Res} (hv : ValidCore K k)
    (hb : K.boundary ∈ k.M.1.L) : ¬ Touchable K k r K.boundary := by
  rintro (h | h | ⟨_, r', _, hr', _⟩)
  · exact h (Or.inl rfl)
  · exact h hb
  · exact hv.chan.2.2 r' hr'

theorem untouched {K : KM} {k : KSt} {r : Res} {w : List Step} (tch : TouchOK K k r w) {ch : E}
    (h : ¬ Touchable K k r ch) :
    (∀ t ∈ w, t ≠ .redc ch) ∧ ∀ (p q : Ref E) (b : U), p.chan = ch → TStep.xfer p q b ∉ w :=
  ⟨fun _t ht he => h (tch.2 ch (he ▸ ht)), fun p q b hp hx => h (hp ▸ tch.1 p q b hx)⟩

theorem owns_keep {K : KM} {k : KSt} {r : Res} {w : List Step} (hl : LegalPath K.ℓ k.M w)
    (tch : TouchOK K k r w) {ch : E} (h : ¬ Touchable K k r ch) {b : U} {σ : Sign}
    (ho : Owns k.M b ⟨ch, σ⟩) : Owns (applyPath k.M w) b ⟨ch, σ⟩ :=
  owns_path hl ho (untouched tch h).1 (fun q c => (untouched tch h).2 _ q c rfl)

theorem term_cre {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} (hadm : AdmKind K k r a d)
    (hk : r.kind = .term) : r.cre ≠ .rho ∧ r.cre ≠ .omega := by
  unfold AdmKind at hadm; rw [hk] at hadm; exact ⟨hadm.1, hadm.2.1⟩

/-- The control link of a live executor other than a terminating initiator is not touched. -/
theorem ctl_untouchable {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) {x : U} {e : Env} (hx : EnvAt K k.M x e)
    (hxa : r.kind = .term → x ≠ a) {ch : E} (hch : CtlChan k e.cre ch) :
    ¬ Touchable K k r ch := by
  rintro (h | h | ⟨hk, hc'⟩)
  · exact h (Or.inr ⟨_, hch⟩)
  · obtain ⟨_, _, _, hm⟩ := hch; exact h hm
  · apply hxa hk
    obtain ⟨r1, h1, ha1, _⟩ := hch
    obtain ⟨r2, h2, ha2, _⟩ := hc'
    have h12 := X.hv.chan.2.1 r1 r2 ch ha1 ha2
    subst h12
    have e1 := cre_of_ctl h1 (origin_tag X.hv hx)
    have e2 := cre_of_ctl h2 (by rw [← X.gen.2.1]; exact origin_tag X.hv X.gen.1)
    exact X.hv.cre.1 x a e d hx X.gen.1 (by rw [e1, X.gen.2.1, e2])

theorem fresh_grant {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) {rq g : EventRef} {b0 : C}
    (hk : r.kind = .prov rq g b0) (c : CreRef) : ¬ Attributed k.J g c := by
  have hadm := X.adm
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨_, _, info, s', v0, svc, nm, α, _, _, _, _, _, ⟨_, hna, _⟩, _⟩ := hadm
  exact hna c

theorem new_unresolved {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) {rq : EventRef}
    (h : r.kind.resolves rq) : ¬ HasOutcome k.J rq := by
  have hadm := X.adm
  unfold AdmKind at hadm
  cases hk : r.kind
  case prov rq' g b0 =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.2.1
  case rej rq' _ =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.1
  case publish rq' =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.2.2.1
  case unpublish rq' =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.2.2.1
  case endorse rq' =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.2.2.1
  case bind rq' =>
    rw [hk] at h hadm; have h' : rq' = rq := h; subst h'; exact hadm.2.2.1
  all_goals (rw [hk] at h; exact (h : False).elim)

theorem child_live {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) {rq g : EventRef} {b0 : C}
    (hk : r.kind = .prov rq g b0) :
    ∃ c, Live K (applyPath k.M w) (.event (k.nextRef .creation)) c := by
  cases X.gam with
  | upd h1 _ _ => exact absurd hk (h1 rq g b0)
  | @prov rq' g' b0' c dc e σ ρc _ heq _ _ hdc =>
    exact ⟨c, dc, by unfold EnvAt; rw [heq]; simp, hdc⟩
  | term hk' => rw [hk] at hk'; cases hk'

/-! ### The clauses -/

theorem c_env {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : EnvelopesOK K (after k r w γ) := by
  intro x hx
  obtain ⟨e, he⟩ := exists_env X.hv X.gam hx
  refine ⟨e, he, ?_⟩
  rcases decode X.hc X.hv X.gen X.gam he with
    ⟨_, _, _, _, _, hB, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hB, _⟩
  · exact hB
  · exact hB

theorem c_cre {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : CreationOK K (after k r w γ) := by
  constructor
  · intro x x' e e' hx hx' hee
    rcases decode X.hc X.hv X.gen X.gam hx with
      ⟨e₀, h₀, _, _, hc₀, _, _⟩ | ⟨rq, g, b0, e1, σ, ρc, _, hxM, huniq, hcre, _⟩ <;>
    rcases decode X.hc X.hv X.gen X.gam hx' with
      ⟨e₀', h₀', _, _, hc₀', _, _⟩ | ⟨rq', g', b0', e1', σ', ρc', _, hxM', huniq', hcre', _⟩
    · exact X.hv.cre.1 x x' e₀ e₀' h₀ h₀' (by rw [hc₀, hc₀', hee])
    · exact (old_ne_next X.hv h₀ (by rw [hc₀, hee, hcre'])).elim
    · exact (old_ne_next X.hv h₀' (by rw [hc₀', ← hee, hcre])).elim
    · exact (huniq x' (FinMap.mem_dom_iff_exists.mpr ⟨_, hx'⟩) hxM').symm
  · intro x e hx
    rcases decode X.hc X.hv X.gen X.gam hx with
      ⟨e₀, h₀, _, _, hc₀, _, _⟩ | ⟨rq, g, b0, _, _, _, hk, _, _, hcre, _⟩
    · rw [← hc₀]
      rcases X.hv.cre.2 x e₀ h₀ with h1 | h1 | ⟨i, rec, rq, g, b0, hi, hk, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨i, rec, rq, g, b0, getElem?_append_of hi, hk, h1⟩)
    · exact Or.inr (Or.inr ⟨k.J.length, ⟨k.gen, r, w, γ⟩, rq, g, b0, getElem?_snoc_last _ _,
        hk, hcre⟩)

theorem c_root {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : RootOK K (after k r w γ) := by
  obtain ⟨⟨ω, ρ, hω, hρ, σ, hoω, hoρ⟩, hroles⟩ := X.hv.root
  have hb : K.boundary ∈ k.M.1.L := hoω.1
  have hnt := touch_boundary (r := r) X.hv hb
  refine ⟨⟨ω, ρ, live_keep X.hc X.gen X.gam hω (fun hk h => (term_cre X.adm hk).2 h.symm),
    live_keep X.hc X.gen X.gam hρ (fun hk h => (term_cre X.adm hk).1 h.symm), σ,
    owns_keep X.leg X.tch hnt hoω, owns_keep X.leg X.tch hnt hoρ⟩, ?_⟩
  intro x e hx hr
  rcases decode X.hc X.hv X.gen X.gam hx with
    ⟨e₀, h₀, hs₀, _, hc₀, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hnr, _⟩
  · rw [← hc₀]; exact hroles x e₀ h₀ (by rw [hs₀]; exact hr)
  · exact absurd hr hnr

theorem c_ctl {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : ControlLinksOK K (after k r w γ) := by
  intro x e hx hω hρ
  rcases decode X.hc X.hv X.gen X.gam hx with
    ⟨e₀, h₀, _, _, hc₀, _, hxa⟩ |
    ⟨rq, g, b0, e1, σ, ρc, hk, _, _, hcre, _, _, _, hal, ho1, ho2, hρc⟩
  · obtain ⟨ch, σ, ρ, hctl, hρl, ho1, ho2⟩ :=
      X.hv.ctl x e₀ h₀ (by rw [hc₀]; exact hω) (by rw [hc₀]; exact hρ)
    have hnt := ctl_untouchable X h₀ hxa hctl
    obtain ⟨r1, h1, hal, hm⟩ := hctl
    refine ⟨ch, σ, ρ, ⟨r1, by rw [← hc₀]; exact h1,
        chanAlloc_keep hal (fun h => hnt (X.tch.2 ch h)),
        mem_path w k.M hm (untouched X.tch hnt).1⟩,
      live_keep X.hc X.gen X.gam hρl (fun hk h => (term_cre X.adm hk).1 h.symm),
      owns_keep X.leg X.tch hnt ho1, owns_keep X.leg X.tch hnt ho2⟩
  · have hal' : (Tag.control, e1) ∈ γ.chans := by rw [X.rok.1]; exact hal
    refine ⟨e1, σ, ρc, ⟨⟨k.gen, k.J.length + 1, .control⟩, by rw [hcre]; rfl,
        chanAlloc_new (rec := (⟨k.gen, r, w, γ⟩ : Rec)) hal', ho1.1⟩,
      live_keep X.hc X.gen X.gam hρc (fun hk' => by rw [hk] at hk'; cases hk'), ho1, ho2⟩

/-- A registry entry's conclusion in `RegistryOK`. -/
def RegEntry (K : KM) (k : KSt) (n : Name) (cre : CreRef) (reg : EventRef) : Prop :=
  cre ≠ .omega ∧ cre ≠ .rho ∧ (∃ x, Live K k.M cre x) ∧ Registered k.J reg n cre

theorem reg_old {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) {ρ' : U} {e₀ : Env}
    (h₀ : EnvAt K k.M ρ' e₀) (hc₀ : e₀.cre = .rho) {n : Name} {cre : CreRef} {reg : EventRef}
    (hn : K.registry e₀.b n = some (cre, reg)) (ht : r.kind = .term → cre ≠ r.cre) :
    RegEntry K (after k r w γ) n cre reg := by
  obtain ⟨h1, h2, ⟨x, hx⟩, h4⟩ := X.hv.reg ρ' e₀ h₀ hc₀ n cre reg hn
  exact ⟨h1, h2, ⟨x, live_keep X.hc X.gen X.gam hx ht⟩, registered_mono h4⟩

/-- Root as the initiator: its new registry. -/
theorem reg_init [DecidableEq Name] {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) (hρ : r.cre = .rho) {n : Name}
    {cre : CreRef} {reg : EventRef} (hn : K.registry r.b' n = some (cre, reg)) :
    RegEntry K (after k r w γ) n cre reg := by
  have hkt : r.kind ≠ .term := fun hk => (term_cre X.adm hk).1 hρ
  have hd : d.cre = .rho := X.gen.2.1.trans hρ
  have old : K.registry d.b n = some (cre, reg) → RegEntry K (after k r w γ) n cre reg :=
    fun h => reg_old X X.gen.1 hd h (fun hk => absurd hk hkt)
  have unchanged : ¬ r.kind.writesRegistry → RegEntry K (after k r w γ) n cre reg :=
    fun hw => old (by rw [← X.gen.2.2.2.2.2.2.2 hρ hw n]; exact hn)
  have hadm := X.adm
  unfold AdmKind at hadm
  cases hk : r.kind
  case publish rq =>
    rw [hk] at hadm
    obtain ⟨_, _, _, info, n0, cre0, hinfo, _, hop, _, h1, h2, ⟨x, hx⟩, _, hreg, hreg'⟩ := hadm
    by_cases hn0 : n = n0
    · subst hn0
      rw [hreg] at hn
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact ⟨h1, h2, ⟨x, live_keep X.hc X.gen X.gam hx (fun h => absurd h hkt)⟩,
        ⟨k.J.length, ⟨k.gen, r, w, γ⟩, getElem?_snoc_last _ _, rfl,
          Or.inl ⟨rq, info, hk, requestInfo_mono hinfo, hop⟩⟩⟩
    · exact old (by rw [← hreg' n hn0]; exact hn)
  case unpublish rq =>
    rw [hk] at hadm
    obtain ⟨_, _, _, info, n0, _, _, _, _, _, hreg, hreg'⟩ := hadm
    by_cases hn0 : n = n0
    · subst hn0; rw [hreg] at hn; cases hn
    · exact old (by rw [← hreg' n hn0]; exact hn)
  case prov rq g b0 =>
    rw [hk] at hadm
    obtain ⟨_, _, info, s', v0, svc, nm, α, hinfo, _, hop, _, _, _, _, _, _, _, hsome, hnone, _⟩ :=
      hadm
    cases nm with
    | none => exact old (by rw [← hnone rfl hρ n]; exact hn)
    | some n0 =>
      obtain ⟨_, _, _, hreg, hreg'⟩ := hsome n0 rfl
      by_cases hn0 : n = n0
      · subst hn0
        rw [hreg] at hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        obtain ⟨c, hcl⟩ := child_live X hk
        exact ⟨(fun h => by cases h), (fun h => by cases h), ⟨c, hcl⟩,
          ⟨k.J.length, ⟨k.gen, r, w, γ⟩, getElem?_snoc_last _ _, rfl,
            Or.inr ⟨rq, g, b0, info, s', v0, svc, hk, requestInfo_mono hinfo, hop, rfl⟩⟩⟩
      · exact old (by rw [← hreg' n hn0]; exact hn)
  all_goals exact unchanged (fun h => by rw [hk] at h; exact h)

theorem c_reg [DecidableEq Name] {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : RegistryOK K (after k r w γ) := by
  intro ρ' dρ' hx hcre n cre reg hn
  show RegEntry K (after k r w γ) n cre reg
  rcases decode X.hc X.hv X.gen X.gam hx with
    ⟨e₀, h₀, _, _, hc₀, _, hxa⟩ | ⟨_, _, _, _, _, _, _, _, _, hcre', _⟩
  rotate_left
  · rw [hcre'] at hcre; cases hcre
  rw [hcre] at hc₀
  have hx' : (applyPath k.M w).2.lookup ρ' = some (K.enc dρ') := hx
  have same : (applyPath k.M w).2.lookup ρ' = k.M.2.lookup ρ' →
      (r.kind = .term → cre ≠ r.cre) → RegEntry K (after k r w γ) n cre reg := fun hl ht => by
    have : dρ' = e₀ :=
      envAt_inj X.hc (show EnvAt K k.M ρ' dρ' by unfold EnvAt; rw [← hl]; exact hx') h₀
    subst this
    exact reg_old X h₀ hc₀ hn ht
  have initρ : ρ' = a → r.cre = .rho := fun h => by
    subst h; rw [← X.gen.2.1, ← envAt_inj X.hc h₀ X.gen.1]; exact hc₀
  cases X.gam with
  | upd _ hkt heq =>
    by_cases hρa : ρ' = a
    · have hρ := initρ hρa
      subst hρa
      rw [heq] at hx'
      simp only [FinMap.lookup_insert, ↓reduceIte, Option.some.injEq] at hx'
      have := X.hc hx'; subst this
      exact reg_init X hρ hn
    · exact same (by rw [heq]; simp [hρa]) (fun h => absurd h hkt)
  | @prov rq g b0 c dc e σ ρc hk heq hcM _ _ =>
    have hρc : ρ' ≠ c := fun h => hcM (h ▸ FinMap.mem_dom_iff_exists.mpr ⟨_, h₀⟩)
    by_cases hρa : ρ' = a
    · have hρ := initρ hρa
      subst hρa
      rw [heq] at hx'
      simp only [FinMap.lookup_insert, hρc, ↓reduceIte, Option.some.injEq] at hx'
      have := X.hc hx'; subst this
      exact reg_init X hρ hn
    · exact same (by rw [heq]; simp [hρa, hρc]) (fun h => by rw [hk] at h; cases h)
  | @term ρc dρ bρ hk heq _ hρ hρcre _ hreg =>
    have hρa : ρ' ≠ a := hxa hk
    by_cases hρρ : ρ' = ρc
    · subst hρρ
      rw [heq] at hx'
      simp only [FinMap.lookup_erase, hρa, ↓reduceIte, FinMap.lookup_insert,
        Option.some.injEq] at hx'
      have := X.hc hx'; subst this
      have hn' : dropCre (K.registry dρ.b n) r.cre = some (cre, reg) := (hreg n).symm.trans hn
      cases hd : K.registry dρ.b n with
      | none => rw [hd] at hn'; cases hn'
      | some p =>
        obtain ⟨c', reg'⟩ := p
        rw [hd] at hn'
        simp only [dropCre] at hn'
        by_cases hcc : c' = r.cre
        · simp [hcc] at hn'
        · simp only [hcc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hn'
          obtain ⟨rfl, rfl⟩ := hn'
          exact reg_old X hρ hρcre hd (fun _ => hcc)
    · exact absurd (X.hv.cre.1 ρ' ρc e₀ dρ h₀ hρ (hc₀.trans hρcre.symm)) hρρ

theorem c_auth {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : AuthorityOK K (after k r w γ) := by
  constructor
  · intro x e hx
    rcases decode X.hc X.hv X.gen X.gam hx with
      ⟨e₀, h₀, _, hα₀, hc₀, _, _⟩ | ⟨rq, g, b0, _, _, _, hk, _, _, hcre, _, _, hiss, _⟩
    · rw [← hα₀, ← hc₀]
      rcases X.hv.auth.1 x e₀ h₀ with h | ⟨c, g, h1, h2, rq, s', h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, g, h1, attributed_mono h2, rq, s', issued_mono h3⟩
    · exact Or.inr ⟨_, g, hcre, ⟨k.J.length, ⟨k.gen, r, w, γ⟩, rq, b0, getElem?_snoc_last _ _,
        hk, hcre⟩, rq, e.s, issued_mono hiss⟩
  · intro g c₁ c₂ h₁ h₂
    rcases attributed_append h₁ with h₁ | ⟨rq, b0, hk, rfl⟩ <;>
    rcases attributed_append h₂ with h₂ | ⟨rq', b0', hk', rfl⟩
    · exact X.hv.auth.2 g c₁ c₂ h₁ h₂
    · exact (fresh_grant X hk' c₁ h₁).elim
    · exact (fresh_grant X hk c₂ h₂).elim
    · rfl

theorem c_out {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : OutcomesOK (after k r w γ) := by
  intro rq i j reci recj hi hj hri hrj
  rcases getElem?_snoc hi with ⟨_, hi'⟩ | ⟨rfl, rfl⟩ <;>
  rcases getElem?_snoc hj with ⟨_, hj'⟩ | ⟨rfl, rfl⟩
  · exact X.hv.out rq i j reci recj hi' hj' hri hrj
  · exact (new_unresolved X hrj ⟨reci, List.mem_of_getElem? hi', hri⟩).elim
  · exact (new_unresolved X hri ⟨recj, List.mem_of_getElem? hj', hrj⟩).elim
  · rfl

theorem c_chan {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {γ : Gamma E Sid Name C} (X : Ctx K k r a d w γ) : ChannelsOK K (after k r w γ) := by
  have hb : K.boundary ∈ k.M.1.L := by
    obtain ⟨⟨_, _, _, _, _, ho, _⟩, _⟩ := X.hv.root; exact ho.1
  have toAlloc : ∀ {τ : Tag} {e : E}, (τ, e) ∈ γ.chans → (τ, e) ∈ allocChans r.kind w :=
    fun h => by rw [← X.rok.1]; exact h
  have newc : ∀ {τ : Tag} {e : E}, (τ, e) ∈ γ.chans →
      e ∉ k.M.1.L ∧ e ∈ (applyPath k.M w).1.L := fun h => X.alc.1 _ _ (toAlloc h)
  refine ⟨?_, ?_, ?_⟩
  · intro r' e h
    rcases chanAlloc_append h with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact mem_path w k.M (X.hv.chan.1 r' e h1) (fun t ht he => h2 (he ▸ ht))
    · exact (newc h2).2
  · intro r1 r2 e h1 h2
    rcases chanAlloc_append h1 with ⟨h1, _⟩ | ⟨hr1, ht1⟩ <;>
    rcases chanAlloc_append h2 with ⟨h2, _⟩ | ⟨hr2, ht2⟩
    · exact X.hv.chan.2.1 r1 r2 e h1 h2
    · exact absurd (X.hv.chan.1 r1 e h1) (newc ht2).1
    · exact absurd (X.hv.chan.1 r2 e h2) (newc ht1).1
    · have htag := X.alc.2 _ _ e (toAlloc ht1) (toAlloc ht2)
      rw [hr1, hr2, htag]
  · intro r' h
    rcases chanAlloc_append h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact X.hv.chan.2.2 r' h1
    · exact (newc h2).1 hb

end Clauses

/-! ## Commit, restore, frame -/

section Steps

/-- A commit preserves `ValidCore`. -/
theorem commit_core [DecidableEq Name] {K : KM} {k k' : KSt} {rp : Res} (hc : ModelContracts K)
    (hv : ValidCore K k) (h : CommitOf K k rp k') : ValidCore K k' := by
  cases h with
  | @mk a d w γ hgen hadm hR hL hRec =>
    obtain ⟨gam, tch, alc⟩ := effect hgen hadm hR hL
    have X : Ctx K k (inst K k rp) a d w γ := ⟨hc, hv, hgen, hadm, hL, hRec, gam, tch, alc⟩
    refine ⟨legalPath_valid hv.1 hL, c_env X, c_cre X, ⟨?_, ?_⟩, c_root X, c_ctl X, c_reg X,
      c_auth X, c_out X, c_chan X⟩
    · intro i rec hi
      rcases getElem?_snoc hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
      · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length hlt]
        exact hv.hist.1 i rec hi'
      · rw [List.take_left, List.take_of_length_le (by simp), replay_snoc, hv.hist.2]
        exact ⟨rp, CommitOf.mk hgen hadm hR hL hRec⟩
    · show replay K (k.J ++ [_]) = applyPath k.M w
      rw [replay_snoc, hv.hist.2]

/-- A commit preserves `Valid_K`: the new record is of the current generation. -/
theorem commit_valid [DecidableEq Name] {K : KM} {k k' : KSt} {rp : Res} (hc : ModelContracts K)
    (hv : Valid K k) (h : CommitOf K k rp k') : Valid K k' := by
  rw [valid_iff] at hv ⊢
  refine ⟨commit_core hc hv.1 h, ?_⟩
  cases h with
  | mk =>
    intro rec hrec
    rcases List.mem_append.mp hrec with h | h
    · exact hv.2 rec h
    · obtain rfl := List.mem_singleton.mp h
      exact Nat.le_refl _

/-- `ValidCore` does not mention the generation. -/
theorem validCore_gen {K : KM} {M : RawState4 U E C} {J : List Rec} {g g' : Nat}
    (h : ValidCore K ⟨M, J, g⟩) : ValidCore K ⟨M, J, g'⟩ := h

/-- Every journal prefix of a legal history, replayed, satisfies `ValidCore`, in any
    generation. -/
theorem prefix_core [DecidableEq Name] {K : KM} (hc : ModelContracts K) (h0 : ValidCore K K.init)
    {J : List Rec} (hL : LegalHistory K J) :
    ∀ i, i ≤ J.length → ∀ g, ValidCore K ⟨replay K (J.take i), J.take i, g⟩
  | 0, _, _ => by rw [List.take_zero]; exact validCore_gen h0
  | i + 1, hi, _ => by
    obtain ⟨rp, hcom⟩ := hL i J[i] (List.getElem?_eq_getElem hi)
    exact validCore_gen (commit_core hc (prefix_core hc h0 hL i (Nat.le_of_lt hi) J[i].gen) hcom)

/-- A restore preserves `Valid_K`. -/
theorem restore_valid [DecidableEq Name] {K : KM} {k k' : KSt} (hc : ModelContracts K) (h0 : ValidCore K K.init)
    (hv : Valid K k) (h : Restore K k k') : Valid K k' := by
  cases h with
  | mk hi _ =>
    rw [valid_iff] at hv ⊢
    exact ⟨prefix_core hc h0 hv.1.hist.1 _ hi _,
      fun rec hrec => Nat.le_succ_of_le (hv.2 rec (List.mem_of_mem_take hrec))⟩

/-- The frame of a commit (K1.7). -/
theorem commit_frame {K : KM} {k k' : KSt} {rp : Res} (h : CommitOf K k rp k') :
    ∃ rec a, k'.J = k.J ++ [rec] ∧ Live K k.M rec.r.cre a ∧
      (∀ x, k.M.2.lookup x ≠ none → k'.M.2.lookup x ≠ k.M.2.lookup x →
        x = a ∨ (Kind.isTerm rec.r.kind ∧ Live K k.M .rho x)) ∧
      (∀ p (h : p.chan ∈ k.M.1.L), (∀ t ∈ rec.w, p.chan ∉ TStep.chans t) →
        ∃ h' : p.chan ∈ k'.M.1.L, k'.M.1.o ⟨p, h'⟩ = k.M.1.o ⟨p, h⟩ ∧
          k'.M.1.h ⟨p, h'⟩ = k.M.1.h ⟨p, h⟩) := by
  cases h with
  | @mk a d w γ hgen hadm hR hL hRec =>
    obtain ⟨gam, -, -⟩ := effect hgen hadm hR hL
    refine ⟨⟨k.gen, inst K k rp, w, γ⟩, a, rfl, ⟨d, hgen.1, hgen.2.1⟩, ?_, ?_⟩
    · intro x hx hne
      show x = a ∨ (Kind.isTerm (inst K k rp).kind ∧ Live K k.M .rho x)
      cases gam with
      | upd _ _ heq =>
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact absurd (by show (applyPath k.M w).2.lookup x = _; rw [heq]; simp [hxa]) hne
      | @prov rq g b0 c dc e σ ρc _ heq hcM =>
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxc : x = c
          · subst hxc
            obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hx
            exact absurd (FinMap.mem_dom_iff_exists.mpr ⟨v, hv⟩) hcM
          · exact absurd (by show (applyPath k.M w).2.lookup x = _; rw [heq]; simp [hxa, hxc])
              hne
      | @term ρc dρ bρ hk heq _ hρ hρcre =>
        by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxρ : x = ρc
          · subst hxρ
            exact Or.inr ⟨by rw [hk]; trivial, dρ, hρ, hρcre⟩
          · exact absurd (by show (applyPath k.M w).2.lookup x = _; rw [heq]; simp [hxa, hxρ])
              hne
    · intro p hp hw
      obtain ⟨hp', ho, hh⟩ := frame_path w k.M hL hp
        (fun t ht he => hw t ht (by rw [he]; exact List.mem_cons_self ..))
        (fun q b hx => hw _ hx (List.mem_cons_self ..))
      exact ⟨hp', ho, hh (fun _ _ hx => hw _ hx (List.mem_cons_self ..))
        (fun _ _ hx => hw _ hx (List.mem_cons_self ..))⟩

end Steps

/-- K-C3 for every Kernel model. -/
theorem k_C3 [DecidableEq Name] (K : KM) : K_C3 K := by
  intro hc hinit
  have h0 : ValidCore K K.init := (valid_iff.mp hinit).1
  refine ⟨fun k k' hv hs => ?_, fun k rp k' _ h => commit_frame h⟩
  rcases hs with ⟨rp, h⟩ | h
  · exact commit_valid hc hv h
  · exact restore_valid hc h0 hv h

/-- Safety from K-A1 and K-C3: every reachable state is valid. -/
theorem safety [DecidableEq Name] {K : KM} (hA1 : K_A1 K) : Safety K := by
  intro k hk
  induction hk with
  | init h => subst h; exact hA1.2.2
  | step _ hs ih => exact ((k_C3 K) hA1.1 hA1.2.2).1 _ _ ih hs

end Entelia.Kernel
