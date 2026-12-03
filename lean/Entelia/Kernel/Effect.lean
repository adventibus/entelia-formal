/-
  Entelia Kernel — the effect of a commit
  Source: `spec/kernel.md` K1.6, K1.7, K3.3, K4.5, K5.1–K5.4.

  From the premises and the realized witness of a commit, kind by kind, what preservation
  (K-C3) needs:
  - the private data afterwards (`GammaEff`): only the initiator's envelope changes, plus the
    new child for a provision, and Root's envelope with the initiator removed for termination;
  - which endpoints the witness moves or removes (`TouchOK`): unprotected or fresh ones, and in
    termination the initiator's own control link;
  - which channels it allocates (`AllocOK`): fresh names, live at the end, one tag each.
-/

import Entelia.Kernel.Frame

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

/-! ## Statements -/

/-- Channel `e` may be moved or removed by the commit of `r` from `k`: it is unprotected, or
    fresh, or the control link of the terminating initiator. -/
def Touchable (K : KM) (k : KSt) (r : Res) (e : E) : Prop :=
  ¬ Protected K k e ∨ e ∉ k.M.1.L ∨ (r.kind = .term ∧ CtlChan k r.cre e)

/-- Every transfer and removal of the witness is on a touchable channel. -/
def TouchOK (K : KM) (k : KSt) (r : Res) (w : List Step) : Prop :=
  (∀ p q b, TStep.xfer p q b ∈ w → Touchable K k r p.chan) ∧
  (∀ e, TStep.redc e ∈ w → Touchable K k r e)

/-- Allocated channels are fresh, live at the end, and allocated under one tag. -/
def AllocOK (k : KSt) (r : Res) (w : List Step) : Prop :=
  (∀ τ e, (τ, e) ∈ allocChans r.kind w → e ∉ k.M.1.L ∧ e ∈ (applyPath k.M w).1.L) ∧
  (∀ τ τ' e, (τ, e) ∈ allocChans r.kind w → (τ', e) ∈ allocChans r.kind w → τ = τ')

/-- The private data after the commit. -/
inductive GammaEff (K : KM) (k : KSt) (r : Res) (a : U) (d : Env) (w : List Step) : Prop
  /-- Only the initiator's envelope changes. -/
  | upd : (∀ rq g b0, r.kind ≠ .prov rq g b0) → r.kind ≠ .term →
      (applyPath k.M w).2 = k.M.2.insert a (K.enc { d with b := r.b' }) →
      GammaEff K k r a d w
  /-- Provision: also the child `c`, with its control link `e` to Root at `ρc`. -/
  | prov {rq g : EventRef} {b0 : C} {c : U} {dc : Env} {e : E} {σ : Sign} {ρc : U} :
      r.kind = .prov rq g b0 →
      (applyPath k.M w).2 = (k.M.2.insert a (K.enc { d with b := r.b' })).insert c (K.enc dc) →
      c ∉ k.M.2.dom → c ≠ a →
      dc.cre = .event (k.nextRef .creation) → (K.spec dc.s).B dc.b →
      ¬ (K.spec dc.s).roles .root → Issued k.J g (.request rq dc.s) dc.α →
      (Tag.control, e) ∈ allocChans r.kind w →
      Owns (applyPath k.M w) c ⟨e, σ⟩ → Owns (applyPath k.M w) ρc ⟨e, σ.flip⟩ →
      Live K k.M .rho ρc →
      GammaEff K k r a d w
  /-- Termination: Root's envelope at `ρc` changes and the initiator is removed. -/
  | term {ρc : U} {dρ : Env} {bρ : C} :
      r.kind = .term →
      (applyPath k.M w).2 = (k.M.2.insert ρc (K.enc { dρ with b := bρ })).erase a →
      a ≠ ρc → EnvAt K k.M ρc dρ → dρ.cre = .rho → (K.spec dρ.s).B bρ →
      (∀ n, K.registry bρ n = dropCre (K.registry dρ.b n) r.cre) →
      GammaEff K k r a d w

/-! ## Path helpers -/

section Helpers

variable {ℓ : C → C → Prop}

theorem legalPath_split : ∀ {M : RawState4 U E C} {w₁ w₂ : List Step},
    LegalPath ℓ M (w₁ ++ w₂) → LegalPath ℓ M w₁ ∧ LegalPath ℓ (applyPath M w₁) w₂
  | _, [], _, h => ⟨trivial, h⟩
  | M, t :: _, _, ⟨h1, h2⟩ =>
    have h := legalPath_split (M := apply M t) h2
    ⟨⟨h1, h.1⟩, h.2⟩

/-- A step that neither transfers an endpoint nor removes a channel. -/
def Quiet (t : Step) : Prop := (∀ p q b, t ≠ .xfer p q b) ∧ ∀ e, t ≠ .redc e

theorem quiet_reads {V : IO E C} {reads : List Step} (h : ReadsFor V reads) :
    ∀ t ∈ reads, Quiet t := by
  induction h with
  | nil => intro t ht; cases ht
  | cons hx _ ih =>
    obtain ⟨u, rfl⟩ := hx
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨(fun _ _ _ h => by cases h), fun _ h => by cases h⟩
    · exact ih t ht

theorem quiet_writes (base : C) : ∀ (W : IO E C), ∀ t ∈ writesFrom (U := U) base W, Quiet t
  | [], _, ht => by cases ht
  | (p, v) :: rest, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨(fun _ _ _ h => by cases h), fun _ h => by cases h⟩
    · exact quiet_writes base rest t ht

theorem quiet_comp (a : U) (x : C) : Quiet (TStep.comp (E := E) a x) :=
  ⟨(fun _ _ _ h => by cases h), fun _ h => by cases h⟩

/-- Ownership survives a path of quiet steps. -/
theorem owns_quiet {w : List Step} {M : RawState4 U E C} (hl : LegalPath ℓ M w)
    (hq : ∀ t ∈ w, Quiet t) {b : U} {p : Ref E} (ho : Owns M b p) : Owns (applyPath M w) b p :=
  owns_path hl ho (fun t ht => (hq t ht).2 _) (fun q c h => (hq _ h).1 p q c rfl)

/-- Duplicates and transfers leave private data unchanged. -/
theorem snd_moves : ∀ (w : List Step) (M : RawState4 U E C),
    (∀ t ∈ w, (∃ a b q f σ, t = TStep.dup a b q f σ) ∨ (∃ p q b, t = TStep.xfer p q b)) →
    (applyPath M w).2 = M.2
  | [], _, _ => rfl
  | t :: w, M, h => by
    have h1 : (apply M t).2 = M.2 := by
      rcases h t (List.mem_cons_self ..) with ⟨a, b, q, f, σ, rfl⟩ | ⟨p, q, b, rfl⟩
      · rfl
      · by_cases hp : p.chan ∈ M.1.L
        · rw [apply_xfer hp]
        · simp only [apply, hp, ↓reduceDIte]
    exact (snd_moves w (apply M t) fun t' ht' => h t' (List.mem_cons_of_mem _ ht')).trans h1

theorem owns_after_xfer {N : RawState4 U E C} {p q : Ref E} {b : U}
    (h : LegalStep ℓ N (.xfer p q b)) : Owns (apply N (.xfer p q b)) b p := by
  obtain ⟨hp, -, -⟩ := h
  rw [apply_xfer hp]
  refine ⟨hp, ?_⟩
  show (if (⟨p, hp⟩ : Endpoint N.1.L) = ⟨p, hp⟩ then b else _) = b
  simp only [↓reduceIte]

/-- Reads, a computation to `base + Out(W)`, writes: only `a` changes, to `base`. -/
theorem plain_core {M : RawState4 U E C} {a : U} {V : IO E C} {reads : List Step} {base : C}
    {W : IO E C} (hR : ReadsFor V reads) (hV : ∀ x ∈ V, Owns M a x.1)
    (hW : ∀ x ∈ W, Owns M a x.1)
    (hl : LegalPath ℓ M (reads ++ [.comp a (base + outSum W)] ++ writesFrom base W)) :
    (applyPath M (reads ++ [.comp a (base + outSum W)] ++ writesFrom base W)).2 =
      M.2.insert a base := by
  obtain ⟨hl12, hl3⟩ := legalPath_split hl
  obtain ⟨hl1, -⟩ := legalPath_split hl12
  have hg := (reads_gamma hR M hl1 hV).1
  have hown : ∀ x ∈ W, Owns (applyPath M reads) a x.1 :=
    fun x hx => owns_quiet hl1 (quiet_reads hR) (hW x hx)
  rw [applyPath_append] at hl3
  rw [applyPath_append, applyPath_append]
  apply FinMap.ext; intro y
  rw [writes_gamma base W _ hl3 hown (by show ((applyPath M reads).2.insert a _).lookup a = _; simp)]
  show (((applyPath M reads).2.insert a _).insert a base).lookup y = _
  by_cases hy : y = a
  · subst hy; simp
  · simp [hy, hg y hy]

/-- Reads, a computation, a middle part that keeps private data and `a`'s outputs, writes. -/
theorem plain_mid {M : RawState4 U E C} {a : U} {V : IO E C} {reads mid : List Step} {base : C}
    {W : IO E C} (hR : ReadsFor V reads) (hV : ∀ x ∈ V, Owns M a x.1)
    (hW : ∀ x ∈ W, Owns M a x.1) (hmid2 : ∀ N : RawState4 U E C, (applyPath N mid).2 = N.2)
    (hmidown : ∀ N : RawState4 U E C, LegalPath ℓ N mid → ∀ x ∈ W, Owns N a x.1 →
      Owns (applyPath N mid) a x.1)
    (hl : LegalPath ℓ M (reads ++ [.comp a (base + outSum W)] ++ mid ++ writesFrom base W)) :
    (applyPath M (reads ++ [.comp a (base + outSum W)] ++ mid ++ writesFrom base W)).2 =
      M.2.insert a base := by
  obtain ⟨hl123, hl4⟩ := legalPath_split hl
  obtain ⟨hl12, hl3⟩ := legalPath_split hl123
  obtain ⟨hl1, -⟩ := legalPath_split hl12
  have hg := (reads_gamma hR M hl1 hV).1
  rw [applyPath_append] at hl3
  have hown : ∀ x ∈ W, Owns (applyPath (applyPath (applyPath M reads)
      [.comp a (base + outSum W)]) mid) a x.1 :=
    fun x hx => hmidown _ hl3 x hx (owns_quiet hl1 (quiet_reads hR) (hW x hx))
  rw [applyPath_append, applyPath_append] at hl4
  rw [applyPath_append, applyPath_append, applyPath_append]
  apply FinMap.ext; intro y
  rw [writes_gamma base W _ hl4 hown (by
    rw [hmid2]; show ((applyPath M reads).2.insert a _).lookup a = _; simp), hmid2]
  show (((applyPath M reads).2.insert a _).insert a base).lookup y = _
  by_cases hy : y = a
  · subst hy; simp
  · simp [hy, hg y hy]

end Helpers

theorem requestInfo_unique {J : List Rec} {rq : EventRef} {info info' : ReqInfo Sid Name C}
    (h : RequestInfo J rq info) (h' : RequestInfo J rq info') : info = info' := by
  obtain ⟨i, rec, hi, rfl, hq⟩ := h
  obtain ⟨i', rec', hi', hrq, hq'⟩ := h'
  have : i = i' := Nat.succ.inj (congrArg EventRef.idx hrq)
  subst this
  rw [hi] at hi'
  cases hi'
  rw [hq] at hq'
  exact Option.some.inj hq'

/-! ## Effects by kind -/

section Kinds

/-- The witness of a kind without removals: allocations come from `alloc_path`. -/
theorem allocOK_of {k : KSt} {r : Res} {w : List Step} {ℓ : C → C → Prop}
    (hl : LegalPath ℓ k.M w) (hnr : ∀ e, TStep.redc e ∉ w) : AllocOK k r w := by
  obtain ⟨-, h1, h2⟩ := alloc_path r.kind w k.M hl hnr
  exact ⟨h1, h2⟩

/-- Plain kinds: reads, one computation, writes of outputs owned by the initiator. -/
theorem plain_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    {W' : IO E C} (hgen : GenAdm K k r a d) (hW' : ∀ x ∈ W', Owns k.M a x.1)
    (hP : Plain K r a d W' w) (hL : LegalPath K.ℓ k.M w)
    (hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0) (hk2 : r.kind ≠ .term) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  obtain ⟨reads, hR, rfl⟩ := hP
  have hq : ∀ t ∈ reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')] ++
      writesFrom (K.enc { d with b := r.b' }) W', Quiet t := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | rfl) | ht
    · exact quiet_reads hR t ht
    · exact quiet_comp _ _
    · exact quiet_writes _ _ t ht
  refine ⟨.upd hk1 hk2 (plain_core hR (fun x hx => (hgen.2.2.2.1 x hx).1) hW' hL),
    ⟨fun p q b h => absurd rfl ((hq _ h).1 p q b), fun e h => absurd rfl ((hq _ h).2 e)⟩,
    allocOK_of hL fun e h => (hq _ h).2 e rfl⟩

/-- K5.2: endpoint moves. -/
theorem move_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hR : Realize K k r a d w)
    (hL : LegalPath K.ℓ k.M w) {cmd : MoveCmd E} (hk : r.kind = .move cmd) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
  have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
  unfold AdmKind at hadm; rw [hk] at hadm
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨reads, t, hRd, ht, rfl⟩ := hR
  have hq : ∀ t' ∈ reads ++ [.comp a (K.enc { d with b := r.b' } + outSum r.W)] ++
      writesFrom (K.enc { d with b := r.b' }) r.W, Quiet t' := by
    intro t' ht'
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with (ht' | rfl) | ht'
    · exact quiet_reads hRd t' ht'
    · exact quiet_comp _ _
    · exact quiet_writes _ _ t' ht'
  have ht' : ((∃ a b q f σ, t = TStep.dup a b q f σ) ∨ (∃ p q b, t = TStep.xfer p q b)) ∧
      (∀ p q b, t = .xfer p q b → ¬ Protected K k p.chan) := by
    cases cmd with
    | dup q σ =>
      obtain ⟨b, f, -, rfl⟩ := ht
      exact ⟨Or.inl ⟨_, _, _, _, _, rfl⟩, fun _ _ _ h => by cases h⟩
    | xfer p q =>
      obtain ⟨b, -, rfl⟩ := ht
      exact ⟨Or.inr ⟨_, _, _, rfl⟩, fun p' q' b' h => by cases h; exact hadm.2.1⟩
  obtain ⟨hLpre, -⟩ := legalPath_split hL
  have hnt : ∀ e, t ≠ .redc e := fun e h => by
    rcases ht'.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  refine ⟨.upd hk1 hk2 ?_, ⟨?_, ?_⟩, allocOK_of hL ?_⟩
  · rw [applyPath_append, snd_moves [t] _ (fun t'' h => by
      rw [List.mem_singleton.mp h]; exact ht'.1)]
    exact plain_core hRd (fun x hx => (hgen.2.2.2.1 x hx).1) hgen.2.2.2.2.1 hLpre
  · intro p q b h
    rcases List.mem_append.mp h with h | h
    · exact absurd rfl ((hq _ h).1 p q b)
    · exact Or.inl (ht'.2 p q b (List.mem_singleton.mp h).symm)
  · intro e h
    rcases List.mem_append.mp h with h | h
    · exact absurd rfl ((hq _ h).2 e)
    · exact absurd (List.mem_singleton.mp h).symm (hnt e)
  · intro e h
    rcases List.mem_append.mp h with h | h
    · exact (hq _ h).2 e rfl
    · exact hnt e (List.mem_singleton.mp h).symm

/-- K5.3: closing a channel. -/
theorem close_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hR : Realize K k r a d w)
    (hL : LegalPath K.ℓ k.M w) {e : E} (hk : r.kind = .close e) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
  have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨-, hprot, -, -, -, hWe⟩ := hadm
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨v₁, v₂, hV, rfl⟩ := hR
  have hRd : ReadsFor r.V ([TStep.read ⟨e, .pos⟩ 0 v₁, TStep.read ⟨e, .neg⟩ 0 v₂] : List Step) := by
    rw [hV]; exact .cons ⟨0, rfl⟩ (.cons ⟨0, rfl⟩ .nil)
  have hall : allocChans r.kind ([(TStep.read ⟨e, .pos⟩ 0 v₁ : Step), TStep.read ⟨e, .neg⟩ 0 v₂,
      .comp a (K.enc { d with b := r.b' } + outSum r.W), .redc e] ++
      writesFrom (K.enc { d with b := r.b' }) r.W) = [] := by
    rw [allocChans_append, allocChans_writes]; rfl
  refine ⟨.upd hk1 hk2 ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine plain_mid (mid := [.redc e]) hRd (fun x hx => (hgen.2.2.2.1 x hx).1)
      hgen.2.2.2.2.1 (fun _ => rfl) ?_ hL
    intro N hN x hx hown
    exact owns_path hN hown (fun t ht h => by
      rw [List.mem_singleton.mp ht] at h; cases h; exact hWe x hx rfl)
      (fun q c h => by cases List.mem_singleton.mp h)
  · intro p q b h
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (h | h | h | h) | h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact absurd rfl ((quiet_writes _ _ _ h).1 p q b)
  · intro e' h
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (h | h | h | h) | h
    · cases h
    · cases h
    · cases h
    · cases h; exact Or.inl hprot
    · exact absurd rfl ((quiet_writes _ _ _ h).2 e')
  · intro τ e' h; rw [hall] at h; cases h
  · intro τ τ' e' h; rw [hall] at h; cases h

theorem owns_spawn_child {N : RawState4 U E C} {a c : U} {v : C} {e : E} {σ : Sign}
    (he : e ∉ N.1.L) : Owns (apply N (.spawn a c v e σ)) c ⟨e, σ.flip⟩ := by
  cases σ
  · exact owns_addChannel_neg he
  · exact owns_addChannel_pos he

theorem owns_spawn_parent {N : RawState4 U E C} {a c : U} {v : C} {e : E} {σ : Sign}
    (he : e ∉ N.1.L) : Owns (apply N (.spawn a c v e σ)) a ⟨e, σ⟩ := by
  cases σ
  · exact owns_addChannel_pos he
  · exact owns_addChannel_neg he

/-- K3.3: provision. -/
theorem prov_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hR : Realize K k r a d w)
    (hL : LegalPath K.ℓ k.M w) {rq g : EventRef} {b0 : C} (hk : r.kind = .prov rq g b0) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  obtain ⟨-, -, -, hV, hW, -, -, -⟩ := hgen
  unfold AdmKind at hadm; rw [hk] at hadm
  obtain ⟨-, -, info₂, s₂, v₂, svc₂, nm₂, α₂, hinfo₂, -, hop₂, -, -, -, -, hB, hnroot, -⟩ := hadm
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨info, s', v0, svc, nm, α, areq, ρc, c, e, σ, reads, W', dupS, ctlS, svcS, hinfo, hop,
    hiss, -, hρ, hRd, hctl, hsvc, hW'd, hw⟩ := hR
  have hs : s₂ = s' := by
    have := requestInfo_unique hinfo hinfo₂
    subst this
    rw [hop] at hop₂
    cases hop₂; rfl
  subst hs
  obtain ⟨dc, hdc⟩ : ∃ dc : Env, dc = ⟨s₂, α, .event (k.nextRef .creation), b0⟩ := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : Env, d' = { d with b := r.b' } := ⟨_, rfl⟩
  have hw2 : w = reads ++ [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ] ++
      (dupS ++ ctlS ++ svcS) ++ [.comp a (K.enc d' + outSum W')] ++
      writesFrom (K.enc d') W' := by
    rw [hw, hdc, hd']; simp only [List.append_assoc]
  subst hw2
  -- outputs are owned by the provider
  have hW'own : ∀ x ∈ W', Owns k.M a x.1 := by
    rcases hW'd with ⟨-, rfl⟩ | ⟨u, -, hu, -, rfl⟩
    · exact hW
    · exact owned_append hW hu
  obtain ⟨hP4, hWr⟩ := legalPath_split hL
  obtain ⟨hP3, hC2⟩ := legalPath_split hP4
  obtain ⟨hP2, hMid⟩ := legalPath_split hP3
  obtain ⟨hRl, hCS⟩ := legalPath_split hP2
  -- the reads
  have hg1 := (reads_gamma hRd k.M hRl (fun x hx => (hV x hx).1)).1
  have hL1 : ∀ x, x ∈ k.M.1.L → x ∈ (applyPath k.M reads).1.L :=
    fun x hx => mem_path _ _ hx (fun t ht => (quiet_reads hRd t ht).2 x)
  have hO1 : ∀ q b, Owns k.M b q → Owns (applyPath k.M reads) b q :=
    fun q b h => owns_quiet hRl (quiet_reads hRd) h
  -- computation and Spawn
  have hCS' := hCS
  obtain ⟨-, ⟨d0, -, hcdom, heL⟩, -⟩ := hCS
  have hcdom' : c ∉ ((applyPath k.M reads).2.insert a (K.enc d' + K.enc dc)).dom := hcdom
  have hca : c ≠ a := fun h => hcdom' (FinMap.mem_dom_iff_exists.mpr ⟨K.enc d' + K.enc dc, by rw [h]; simp⟩)
  have hcM : c ∉ k.M.2.dom := by
    rw [FinMap.not_mem_dom_iff, ← hg1 c hca]
    have := FinMap.not_mem_dom_iff.mp hcdom'
    simpa [hca] using this
  have heM : e ∉ k.M.1.L := fun h => heL (hL1 e h)
  have hN2 : applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ]) =
      apply (apply (applyPath k.M reads) (.comp a (K.enc d' + K.enc dc)))
        (.spawn a c (K.enc dc) e σ) := by
    rw [applyPath_append]; rfl
  have heN2 : e ∈ (applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ])).1.L := by
    rw [hN2]; show e ∈ ((applyPath k.M reads).1.addChannelOrient σ e a c).L
    rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inl rfl)
  have hsubN2 : ∀ x, x ∈ k.M.1.L → x ∈ (applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ])).1.L := by
    intro x hx; rw [hN2]; show x ∈ ((applyPath k.M reads).1.addChannelOrient σ e a c).L
    rw [addChannelOrient_L]; exact FinSet.mem_insert.mpr (Or.inr (hL1 x hx))
  have hchild : Owns (applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ])) c ⟨e, σ.flip⟩ := by
    rw [hN2]; exact owns_spawn_child heL
  have hparent : Owns (applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ])) a ⟨e, σ⟩ := by
    rw [hN2]; exact owns_spawn_parent heL
  have hOld2 : ∀ q b, Owns k.M b q → Owns (applyPath k.M (reads ++
      [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ])) b q := by
    intro q b h; rw [hN2]
    exact owns_path (w := [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ])
      (M := applyPath k.M reads) hCS' (hO1 q b h)
      (by simp) (by simp)
  generalize hN2' : applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ]) = N2 at heN2 hsubN2 hchild hparent hOld2 hMid
  -- the middle: Duplicate of the service link, transfers of the control and service links
  have hmidF : (∀ t ∈ dupS ++ ctlS ++ svcS,
        (∃ a b q f σ, t = TStep.dup a b q f σ) ∨ (∃ p q b, t = TStep.xfer p q b)) ∧
      (∀ p q b, TStep.xfer p q b ∈ dupS ++ ctlS ++ svcS → p = ⟨e, σ⟩ ∨ p.chan ∉ N2.1.L) ∧
      Owns (applyPath N2 (dupS ++ ctlS ++ svcS)) ρc ⟨e, σ⟩ := by
    obtain ⟨hMid12, hS⟩ := legalPath_split hMid
    obtain ⟨hD, hCt⟩ := legalPath_split hMid12
    -- the service steps move only the fresh service endpoint
    obtain ⟨hDdup, hSx⟩ : (∀ t ∈ dupS, ∃ b q f σ', t = TStep.dup a b q f σ') ∧
        (∀ t ∈ svcS, ∃ p q b, t = TStep.xfer p q b ∧ p.chan ∉ N2.1.L) := by
      rcases hsvc with ⟨-, rfl, rfl⟩ | ⟨f, σ₂, -, rfl, hs⟩
      · exact ⟨(fun t h => by cases h), fun t h => by cases h⟩
      · have hf : f ∉ N2.1.L := hD.1.2.2
        refine ⟨fun t h => ⟨_, _, _, _, List.mem_singleton.mp h⟩, ?_⟩
        rcases hs with ⟨-, rfl⟩ | ⟨u, -, -, -, rfl⟩
        · exact fun t h => by cases h
        · intro t h; exact ⟨_, _, _, List.mem_singleton.mp h, hf⟩
    have hCx : (a = ρc ∧ ctlS = []) ∨ (∃ v, ctlS = [.xfer ⟨e, σ⟩ v ρc]) := by
      rcases hctl with h | ⟨v, -, -, -, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, h⟩
    have hctlx : ∀ t ∈ ctlS, ∃ v, t = TStep.xfer ⟨e, σ⟩ v ρc := by
      rcases hCx with ⟨-, rfl⟩ | ⟨v, rfl⟩
      · exact fun t h => by cases h
      · exact fun t h => ⟨v, List.mem_singleton.mp h⟩
    have hsvcOwn : ∀ N : RawState4 U E C, LegalPath K.ℓ N svcS → Owns N ρc ⟨e, σ⟩ →
        Owns (applyPath N svcS) ρc ⟨e, σ⟩ := by
      intro N hN ho
      refine owns_path hN ho (fun t ht h => ?_) (fun q b h => ?_)
      · obtain ⟨_, _, _, rfl, -⟩ := hSx t ht; cases h
      · obtain ⟨p, q', b', h', hp⟩ := hSx _ h
        cases h'; exact hp heN2
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · obtain ⟨b, q, f, σ', rfl⟩ := hDdup t ht; exact Or.inl ⟨_, _, _, _, _, rfl⟩
      · obtain ⟨v, rfl⟩ := hctlx t ht; exact Or.inr ⟨_, _, _, rfl⟩
      · obtain ⟨p, q, b, rfl, -⟩ := hSx t ht; exact Or.inr ⟨_, _, _, rfl⟩
    · intro p q b ht
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · obtain ⟨_, _, _, _, h⟩ := hDdup _ ht; cases h
      · obtain ⟨v, h⟩ := hctlx _ ht; cases h; exact Or.inl rfl
      · obtain ⟨p', q', b', h, hp⟩ := hSx _ ht; cases h; exact Or.inr hp
    · rw [applyPath_append, applyPath_append]
      apply hsvcOwn _ (by rw [← applyPath_append]; exact hS)
      rcases hCx with ⟨rfl, rfl⟩ | ⟨v, rfl⟩
      · exact owns_path hD hparent (fun t ht h => by obtain ⟨_, _, _, _, rfl⟩ := hDdup t ht; cases h)
          (fun q b h => by obtain ⟨_, _, _, _, h'⟩ := hDdup _ h; cases h')
      · exact owns_after_xfer hCt.1
  obtain ⟨hmidM, hmidX, hroot⟩ := hmidF
  have hmidR : ∀ e', TStep.redc e' ∉ dupS ++ ctlS ++ svcS := fun e' h => by
    rcases hmidM _ h with ⟨_, _, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
  have hmid2 : (applyPath N2 (dupS ++ ctlS ++ svcS)).2 = N2.2 := snd_moves _ _ hmidM
  generalize dupS ++ ctlS ++ svcS = mid at hMid hC2 hWr hmidM hmidX hroot hmidR hmid2 hL ⊢
  rw [applyPath_append k.M (reads ++ [_, _]) mid, hN2'] at hC2
  rw [applyPath_append k.M (reads ++ [_, _] ++ mid) [_], applyPath_append k.M (reads ++ [_, _]) mid,
    hN2'] at hWr
  have hfin : applyPath k.M (reads ++ [.comp a (K.enc d' + K.enc dc), .spawn a c (K.enc dc) e σ] ++
      mid ++ [.comp a (K.enc d' + outSum W')] ++ writesFrom (K.enc d') W') =
      applyPath (applyPath (applyPath N2 mid) [.comp a (K.enc d' + outSum W')])
        (writesFrom (K.enc d') W') := by
    rw [applyPath_append, applyPath_append k.M (reads ++ [_, _] ++ mid) [_],
      applyPath_append k.M (reads ++ [_, _]) mid, hN2']
  have hN2snd : N2.2 = ((applyPath k.M reads).2.insert a (K.enc d' + K.enc dc)).insert c
      (K.enc dc) := by rw [← hN2', hN2]; rfl
  -- outputs are still the provider's at the writes
  have hW4 : ∀ x ∈ W', Owns (applyPath (applyPath N2 mid) [.comp a (K.enc d' + outSum W')]) a x.1 := by
    intro x hx
    have h0 := hW'own x hx
    have h3 : Owns (applyPath N2 mid) a x.1 := by
      refine owns_path hMid (hOld2 _ _ h0) (fun t ht h => hmidR _ (h ▸ ht)) (fun q b h => ?_)
      rcases hmidX _ _ _ h with h' | h'
      · have := h0.mem; rw [h'] at this; exact heM this
      · exact h' (hsubN2 _ h0.mem)
    exact h3
  have hgam := writes_gamma (K.enc d') W' _ hWr hW4
    (by show ((applyPath N2 mid).2.insert a _).lookup a = _; simp)
  -- the child and Root hold the two ends of the control link
  have hchildF : Owns (applyPath (applyPath (applyPath N2 mid) [.comp a (K.enc d' + outSum W')])
      (writesFrom (K.enc d') W')) c ⟨e, σ.flip⟩ := by
    have h3 : Owns (applyPath N2 mid) c ⟨e, σ.flip⟩ := by
      refine owns_path hMid hchild (fun t ht h => hmidR _ (h ▸ ht)) (fun q b h => ?_)
      rcases hmidX _ _ _ h with h' | h'
      · exact Sign.flip_ne_self σ (congrArg Ref.sign h')
      · exact h' heN2
    exact owns_quiet hWr (quiet_writes _ _) h3
  have hrootF : Owns (applyPath (applyPath (applyPath N2 mid) [.comp a (K.enc d' + outSum W')])
      (writesFrom (K.enc d') W')) ρc ⟨e, σ.flip.flip⟩ := by
    rw [Sign.flip_flip]; exact owns_quiet hWr (quiet_writes _ _) hroot
  -- every transfer is of a fresh endpoint; nothing is removed
  have hxf : ∀ p q b, TStep.xfer p q b ∈ reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ] ++ mid ++ [.comp a (K.enc d' + outSum W')] ++
      writesFrom (K.enc d') W' → p.chan ∉ k.M.1.L := by
    intro p q b h
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (((h | h | h) | h) | h) | h
    · exact absurd rfl ((quiet_reads hRd _ h).1 p q b)
    · cases h
    · cases h
    · rcases hmidX _ _ _ h with h' | h'
      · rw [h']; exact heM
      · exact fun h'' => h' (hsubN2 _ h'')
    · cases h
    · exact absurd rfl ((quiet_writes _ _ _ h).1 p q b)
  have hnr : ∀ e', TStep.redc e' ∉ reads ++ [.comp a (K.enc d' + K.enc dc),
      .spawn a c (K.enc dc) e σ] ++ mid ++ [.comp a (K.enc d' + outSum W')] ++
      writesFrom (K.enc d') W' := by
    intro e' h
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with (((h | h | h) | h) | h) | h
    · exact (quiet_reads hRd _ h).2 e' rfl
    · cases h
    · cases h
    · exact hmidR e' h
    · cases h
    · exact (quiet_writes _ _ _ h).2 e' rfl
  refine ⟨GammaEff.prov (dc := dc) (e := e) (σ := σ.flip) (ρc := ρc) hk ?_ hcM hca
    (by rw [hdc]) (by rw [hdc]; exact hB) (by rw [hdc]; exact hnroot) (by rw [hdc]; exact hiss)
    ?_ (by rw [hfin]; exact hchildF) (by rw [hfin]; exact hrootF) hρ,
    ⟨fun p q b h => Or.inr (Or.inl (hxf p q b h)), fun e' h => absurd h (hnr e')⟩,
    allocOK_of hL hnr⟩
  · rw [hfin, ← hd']
    apply FinMap.ext; intro y
    rw [hgam y]
    show (((applyPath N2 mid).2.insert a _).insert a _).lookup y = _
    rw [hmid2, hN2snd]
    by_cases hya : y = a
    · subst hya; simp [Ne.symm hca]
    · by_cases hyc : y = c
      · subst hyc; simp [hya]
      · simp [hya, hyc, hg1 y hya]
  · rw [allocChans_eq]
    exact List.mem_filterMap.mpr ⟨.spawn a c (K.enc dc) e σ, by simp, rfl⟩

/-- K4.5: binding. -/
theorem bind_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hgen : GenAdm K k r a d) (hR : Realize K k r a d w)
    (hL : LegalPath K.ℓ k.M w) {rq : EventRef} (hk : r.kind = .bind rq) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
  have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨info, n, reg, creb, areq, bb, ea, eb, σa, σb, f, σ, reads, W', -, -, -, -, -, -, -,
    hoa, hob, hW'eq, hRd, hw⟩ := hR
  have hw2 : w = reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')] ++
      [.dup a bb ⟨eb, σb⟩ f σ, .xfer ⟨f, σ⟩ ⟨ea, σa⟩ areq] ++
      writesFrom (K.enc { d with b := r.b' }) W' := by
    rw [hw]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  subst hw2
  have hW' : ∀ x ∈ W', Owns k.M a x.1 := by
    rw [hW'eq]; intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hgen.2.2.2.2.1 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hoa
      · rw [List.mem_singleton.mp hx]; exact hob
  have hmidM : ∀ t ∈ ([.dup a bb ⟨eb, σb⟩ f σ, .xfer ⟨f, σ⟩ ⟨ea, σa⟩ areq] : List Step),
      (∃ a b q f σ, t = TStep.dup a b q f σ) ∨ (∃ p q b, t = TStep.xfer p q b) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl ⟨_, _, _, _, _, rfl⟩
    · rw [List.mem_singleton.mp ht]; exact Or.inr ⟨_, _, _, rfl⟩
  obtain ⟨hP3, -⟩ := legalPath_split hL
  obtain ⟨hP2, hMid⟩ := legalPath_split hP3
  have hfresh : f ∉ k.M.1.L := by
    have hf : f ∉ (applyPath k.M (reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')])).1.L :=
      hMid.1.2.2
    intro h
    refine hf (mem_path _ _ h (fun t ht => ?_))
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact (quiet_reads hRd t ht).2 f
    · exact (quiet_comp _ _).2 f
  have hq : ∀ t ∈ reads ++ [.comp a (K.enc { d with b := r.b' } + outSum W')] ++
      [.dup a bb ⟨eb, σb⟩ f σ, .xfer ⟨f, σ⟩ ⟨ea, σa⟩ areq] ++
      writesFrom (K.enc { d with b := r.b' }) W',
      (∀ p q b, t = .xfer p q b → p.chan ∉ k.M.1.L) ∧ ∀ e, t ≠ .redc e := by
    intro t ht
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with ((ht | rfl) | rfl | rfl) | ht
    · exact ⟨fun p q b h => absurd h ((quiet_reads hRd t ht).1 p q b),
        (quiet_reads hRd t ht).2⟩
    · exact ⟨(fun _ _ _ h => by cases h), fun _ h => by cases h⟩
    · exact ⟨(fun _ _ _ h => by cases h), fun _ h => by cases h⟩
    · exact ⟨(fun p q b h => by cases h; exact hfresh), fun _ h => by cases h⟩
    · exact ⟨fun p q b h => absurd h ((quiet_writes _ _ t ht).1 p q b),
        (quiet_writes _ _ t ht).2⟩
  refine ⟨.upd hk1 hk2 ?_, ⟨fun p q b h => Or.inr (Or.inl ((hq _ h).1 p q b rfl)),
    fun e h => absurd rfl ((hq _ h).2 e)⟩, allocOK_of hL fun e h => (hq _ h).2 e rfl⟩
  refine plain_mid hRd (fun x hx => (hgen.2.2.2.1 x hx).1) hW' (fun N => snd_moves _ N hmidM)
    ?_ hL
  intro N hN x _ hown
  refine owns_path hN hown (fun t ht h => ?_) (fun q b h => ?_)
  · rcases hmidM t ht with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  · rcases List.mem_cons.mp h with h | h
    · cases h
    · have h' := List.mem_singleton.mp h
      injection h' with h1
      have hm := hown.mem
      rw [h1] at hm
      exact hN.1.2.2 hm

/-- K5.4: Root's private data after a termination witness. -/
theorem term_gamma {ℓ : C → C → Prop} {M : RawState4 U E C} {a ρc : U} {e : E} {σ : Sign}
    {v₁ v₂ Y yρ : C} (ho : Owns M a ⟨e, σ⟩) (hρ : M.2.lookup ρc = some yρ)
    (hl : LegalPath ℓ M [.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁, .read ⟨e, .neg⟩ 0 v₂,
      .comp ρc Y, .redc e, .rede a]) :
    a ≠ ρc ∧ (applyPath M [.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁,
      .read ⟨e, .neg⟩ 0 v₂, .comp ρc Y, .redc e, .rede a]).2 = (M.2.insert ρc Y).erase a := by
  obtain ⟨g, m⟩ := M
  obtain ⟨hp, hSo⟩ := ho
  obtain ⟨⟨hp', hq', _, hSo', hne⟩, -⟩ := hl
  have hne' : a ≠ ρc := by rw [← hSo]; exact hne
  let S : Endpoint g.L := ⟨⟨e, σ⟩, hp⟩
  let P : Endpoint g.L := ⟨⟨e, .pos⟩, hp⟩
  let N : Endpoint g.L := ⟨⟨e, .neg⟩, hp⟩
  let g1 := g.reassign S ρc
  have hM1 : apply (g, m) (.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc) = (g1, m) := apply_xfer hp
  have hown : ∀ s : Sign, g1.o ⟨⟨e, s⟩, hp⟩ = ρc := by
    intro s
    show (if (⟨⟨e, s⟩, hp⟩ : Endpoint g.L) = S then ρc else g.o ⟨⟨e, s⟩, hp⟩) = ρc
    split
    · rfl
    · next hne' =>
      have : s = σ.flip := by
        cases s <;> cases σ <;> first | rfl | exact absurd rfl hne'
      subst this; exact hSo'
  let g2 := g1.updatePayload P 0
  let m2 := m.insert ρc (yρ + v₁)
  have hM2 : apply (g1, m) (.read ⟨e, .pos⟩ 0 v₁) = (g2, m2) :=
    apply_read' (M := (g1, m)) (p := ⟨e, .pos⟩) hp (hown .neg) hρ
  have hl2 : m2.lookup ρc = some (yρ + v₁) := by simp [m2]
  let g3 := g2.updatePayload N 0
  let m3 := m2.insert ρc (yρ + v₁ + v₂)
  have hM3 : apply (g2, m2) (.read ⟨e, .neg⟩ 0 v₂) = (g3, m3) :=
    apply_read' (M := (g2, m2)) (p := ⟨e, .neg⟩) hp (hown .pos) hl2
  refine ⟨hne', ?_⟩
  show (applyPath (apply (g, m) (.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc)) _).2 = _
  rw [hM1]
  show (applyPath (apply (g1, m) (.read ⟨e, .pos⟩ 0 v₁)) _).2 = _
  rw [hM2]
  show (applyPath (apply (g2, m2) (.read ⟨e, .neg⟩ 0 v₂)) _).2 = _
  rw [hM3]
  show (m3.insert ρc Y).erase a = _
  apply FinMap.ext; intro y
  by_cases hya : y = a
  · subst hya; simp
  · by_cases hyρ : y = ρc
    · subst hyρ; simp [hya]
    · simp [hya, hyρ, m3, m2]

/-- K5.4: termination. -/
theorem term_effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hR : Realize K k r a d w) (hL : LegalPath K.ℓ k.M w) (hk : r.kind = .term) :
    GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  unfold Realize at hR; rw [hk] at hR
  obtain ⟨ρc, dρ, bρ, e, σ, v₁, v₂, hEnvρ, hρcre, hctl, ho, -, -, habs, rfl⟩ := hR
  obtain ⟨hne, heq⟩ := term_gamma ho hEnvρ hL
  have hall : allocChans r.kind ([.xfer ⟨e, σ⟩ ⟨e, σ⟩ ρc, .read ⟨e, .pos⟩ 0 v₁,
      .read ⟨e, .neg⟩ 0 v₂, .comp ρc (K.enc { dρ with b := bρ }), .redc e, .rede a] : List Step) =
      [] := rfl
  refine ⟨.term hk heq hne hEnvρ hρcre habs.2.1 habs.2.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p q b h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h <;> cases h
    exact Or.inr (Or.inr ⟨hk, hctl⟩)
  · intro e' h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h | h | h <;> cases h
    exact Or.inr (Or.inr ⟨hk, hctl⟩)
  · intro τ e' h; rw [hall] at h; cases h
  · intro τ τ' e' h; rw [hall] at h; cases h

/-- The effect of every commit. -/
theorem effect {K : KM} {k : KSt} {r : Res} {a : U} {d : Env} {w : List Step}
    (hgen : GenAdm K k r a d) (hadm : AdmKind K k r a d) (hR : Realize K k r a d w)
    (hL : LegalPath K.ℓ k.M w) : GammaEff K k r a d w ∧ TouchOK K k r w ∧ AllocOK k r w := by
  have hW := hgen.2.2.2.2.1
  cases hk : r.kind with
  | ord req =>
    have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
    have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
    have hvia : ∀ decl, req = some decl → ∀ p, decl.via = some p → Owns k.M a p := by
      unfold AdmKind at hadm; rw [hk] at hadm; exact hadm.2
    unfold Realize at hR; rw [hk] at hR
    obtain ⟨W', hP, hW'⟩ := hR
    refine plain_effect hgen ?_ hP hL hk1 hk2
    rcases req with _ | ⟨_ | p, op⟩
    · rw [hW']; exact hW
    · rw [hW']; exact hW
    · rw [hW']; exact owned_append hW (hvia _ rfl p rfl)
  | issue subj α | revoke g | publish rq | unpublish rq | endorse rq =>
    have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
    have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
    unfold Realize at hR; rw [hk] at hR
    exact plain_effect hgen hW hR hL hk1 hk2
  | rej rq reason =>
    have hk1 : ∀ rq g b0, r.kind ≠ .prov rq g b0 := fun _ _ _ h => by rw [hk] at h; cases h
    have hk2 : r.kind ≠ .term := fun h => by rw [hk] at h; cases h
    unfold Realize at hR; rw [hk] at hR
    obtain ⟨info, W', -, hP, hW'⟩ := hR
    refine plain_effect hgen ?_ hP hL hk1 hk2
    rcases hW' with ⟨-, rfl⟩ | ⟨areq, u, -, -, hu, -, rfl⟩
    · exact hW
    · exact owned_append hW hu
  | move cmd => exact move_effect hgen hadm hR hL hk
  | close e => exact close_effect hgen hadm hR hL hk
  | prov rq g b0 => exact prov_effect hgen hadm hR hL hk
  | bind rq => exact bind_effect hgen hR hL hk
  | term => exact term_effect hR hL hk
  | absorb cre => unfold AdmKind at hadm; rw [hk] at hadm; exact hadm.elim

end Kinds

end Entelia.Kernel
